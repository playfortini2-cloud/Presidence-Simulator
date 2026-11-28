// Simulador de Presidente — servidor para 2 jogadores (Node + WebSocket)
const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const PORT = process.env.PORT || 3000, SPEED = +process.env.SPEED || 1;

const MAP = ["....###.......","..#######.....",".##########...",".###########..",".############.","..###########.","..###########.","...##########.","...#########..","....########..","....#######...",".....######...",".....#####....","......###....."];
const LAND = new Set(); MAP.join('').split('').forEach((c, i) => { if (c == '#') LAND.add(i); });
const AREAS = ['saude', 'edu', 'seg'], NAMES = { saude: 'saúde', edu: 'educação', seg: 'segurança' };
const IMP = { baixo: [3, 5], medio: [5, 1], alto: [10, -2] };
const MAXCELLS = 20, MAXSTATES = 5;
const COST = { soldado: 2, arma: 5, mina: 24, fazenda: 12 };
const cl = (v, a, b) => Math.max(a, Math.min(b, v));
const clean = s => String(s || '').replace(/[<>&"'\\]/g, '').trim().slice(0, 20);

let G;
function newGame() { G = { phase: 'lobby', t: 0, P: [null, null], winner: null, glog: [], n: 0, rep: null, hist: [] }; }
function newPlayer(token) { return { token, name: '', ready: false, online: false, ws: null, caixa: 50, imp: 'medio', soldados: 0, armas: 0, atkCd: 0, colCd: 0, war: null, states: [], sid: 1, log: [] }; }
function newDem(s, cm = 1) { AREAS.forEach(k => s.dem[k] = Math.ceil((1 + Math.floor(Math.random() * 3)) * cm)); }
function newState(p, name) { const s = { id: p.sid++, name, cells: [], st: { saude: 50, edu: 50, seg: 50 }, inv: { saude: 0, edu: 0, seg: 0 }, dem: {}, eco: 100, ecoN: 0, cd: 0, builds: {} }; newDem(s); return s; }
const pib = p => p.states.reduce((a, s) => a + s.eco, 0);
// Tamanho do país: mais quadrados = mais imposto, mas custos de saúde/educação/segurança/economia maiores
const cells = p => p.states.reduce((a, s) => a + s.cells.length, 0);
const rules = p => { const cm = 1 + 0.08 * Math.max(0, cells(p) - 1); return { cm, cap: Math.ceil(6 * cm), t1: 2 * cm, t2: 5 * cm }; };
const taxM = s => 1 + 0.15 * Math.max(0, s.cells.length - 1);
// Saúde aumenta a arrecadação (×0,75 a ×1,25); educação aumenta o crescimento e o retorno do investimento na economia
const hf = s => 0.75 + 0.5 * s.st.saude / 100;
const ECO_GAIN = 0.04;
const power = p => p.soldados + Math.min(p.armas, p.soldados) * 4;
const lg = (p, t) => { p.log.unshift(t); p.log.length = Math.min(p.log.length, 30); };
const gl = t => { G.glog.unshift(t); G.glog.length = Math.min(G.glog.length, 30); };
function owner(cell) { for (const p of G.P) if (p) for (const s of p.states) if (s.cells.includes(cell)) return { p, s }; return null; }
function restart() {
  Object.assign(G, { t: 0, winner: null, glog: [], n: 0, rep: null, hist: [] });
  G.P.forEach(p => p && Object.assign(p, { ready: false, caixa: 50, imp: 'medio', soldados: 0, armas: 0, atkCd: 0, colCd: 0, war: null, states: [], sid: 1, log: [] }));
  G.phase = G.P[0] && G.P[1] ? 'setup' : 'lobby';
}

// ---------- Preparação ----------
function setup(p, m) {
  const s = p.states.find(x => x.id === m.stateId);
  if (m.type === 'unready') { p.ready = false; return; }
  if (p.ready) return;
  switch (m.type) {
    case 'name': p.name = clean(m.name); break;
    case 'addState': if (p.states.length < MAXSTATES) p.states.push(newState(p, clean(m.name) || 'Estado ' + p.sid)); break;
    case 'delState': if (s) p.states.splice(p.states.indexOf(s), 1); break;
    case 'paint': {
      if (!s || !LAND.has(m.cell)) break;
      const o = owner(m.cell);
      if (o && o.p !== p) break;
      if (o && o.s === s) { s.cells.splice(s.cells.indexOf(m.cell), 1); break; }
      if (o) { o.s.cells.splice(o.s.cells.indexOf(m.cell), 1); s.cells.push(m.cell); break; }
      if (p.states.reduce((a, x) => a + x.cells.length, 0) < MAXCELLS) s.cells.push(m.cell);
      break;
    }
    case 'ready': {
      const nm = clean(m.name);
      if (!nm || !p.states.length || p.states.some(x => !x.cells.length)) break;
      p.name = nm; p.ready = true;
      if (G.P.every(q => q && q.ready)) { G.phase = 'playing'; gl('🏁 O jogo começou!'); }
    }
  }
}

// ---------- Jogo ----------
function act(p, m) {
  if (m.type === 'attack') return startWar(p, m.stateId, m.pct);
  if (m.type === 'retreat') return p.war && endWar(p, 'retreat');
  const s = p.states.find(x => x.id === m.stateId);
  switch (m.type) {
    case 'inv': if (s && AREAS.includes(m.area) && p.caixa >= 1 && s.inv[m.area] < rules(p).cap) { p.caixa--; s.inv[m.area]++; } break;
    case 'imp': if (IMP[m.imp]) p.imp = m.imp; break;
    case 'eco': { if (!s) break; const c = Math.round((5 + s.ecoN) * rules(p).cm); if (s.cd <= 0 && p.caixa >= c) { const g = ECO_GAIN * (0.5 + s.st.edu / 100); p.caixa -= c; s.eco *= 1 + g; s.ecoN++; s.cd = 60; lg(p, `${s.name}: economia +${(g * 100).toFixed(1).replace('.', ',')}% (R$ ${c} mi).`); } break; }
    case 'build': {
      const c = COST[m.t];
      if (!s || !(m.t == 'mina' || m.t == 'fazenda') || !s.cells.includes(m.cell) || s.builds[m.cell] || p.caixa < c) break;
      p.caixa -= c; s.builds[m.cell] = m.t; lg(p, `${s.name}: construiu ${m.t} (−R$ ${c} mi).`); break;
    }
    case 'colonize': {
      if (!s || !LAND.has(m.cell) || owner(m.cell) || !adjacent(s, m.cell) || p.colCd > 0 || power(p) < colReq(p)) break;
      p.colCd = 10; p.soldados = Math.max(0, p.soldados - (1 + Math.floor(p.soldados * 0.03)));
      s.cells.push(m.cell); lg(p, `${s.name}: ocupou território livre (agora ${s.cells.length} quadrados).`);
      gl(`🌱 ${p.name} ocupou um território livre para ${s.name}.`); break;
    }
    case 'buy': {
      const q = m.qty == 10 ? 10 : 1, c = COST[m.what];
      if ((m.what == 'soldado' || m.what == 'arma') && p.caixa >= c * q) { p.caixa -= c * q; p[m.what == 'soldado' ? 'soldados' : 'armas'] += q; }
      break;
    }
  }
}
const sold = (sol, arm) => sol + Math.min(arm, sol) * 4;
const foe = a => G.P[1 - G.P.indexOf(a)];
const defense = (d, s) => sold(d.soldados, d.armas) * (1 + s.st.seg / 100) * 1.25 + 5 + s.cells.length * 3;
const resist = s => 60 + s.cells.length * 20;
function startWar(a, tid, pct) {
  const d = foe(a), s = d.states.find(x => x.id === tid);
  if (!s || a.war || a.atkCd > 0) return;
  pct = [25, 50, 100].includes(pct) ? pct : 50;
  const sol = Math.floor(a.soldados * pct / 100), arm = Math.floor(a.armas * pct / 100);
  if (sol < 5) return;
  a.soldados -= sol; a.armas -= arm;
  a.war = { sid: tid, name: s.name, sol, arm, prog: 0, res: resist(s), t: 0, A: 0, D: 0 };
  gl(`🚀 ${a.name} invadiu ${s.name}, de ${d.name}, com ${sol} soldados e ${arm} armas!`);
}
function endWar(a, how) {
  const w = a.war, d = foe(a), s = d.states.find(x => x.id === w.sid);
  a.soldados += w.sol; a.armas += w.arm; a.war = null; a.atkCd = 30;
  if (how === 'win' && s) {
    d.states.splice(d.states.indexOf(s), 1); s.id = a.sid++;
    AREAS.forEach(k => { s.st[k] = Math.floor(s.st[k] * .7); s.inv[k] = 0; });
    a.states.push(s);
    gl(`⚔️ ${a.name} conquistou e anexou ${s.name}, de ${d.name}!`);
    if (!d.states.length) { G.phase = 'over'; G.winner = G.P.indexOf(a); gl(`🏆 ${a.name} venceu a guerra!`); }
  } else if (how === 'retreat') gl(`🏳️ ${a.name} recuou da invasão a ${w.name}.`);
  else gl(`🛡️ ${d.name} resistiu à invasão de ${a.name} em ${w.name}.`);
}
function warTick(a) {
  const w = a.war; if (!w || G.phase !== 'playing') return;
  const d = foe(a), s = d.states.find(x => x.id === w.sid);
  if (!s) return endWar(a, 'lose');
  w.t++;
  const A = sold(w.sol, w.arm), D = defense(d, s), r = A / (A + D);
  w.A = A; w.D = D; w.res = resist(s);
  w.prog = cl(w.prog + 10 * (2 * r - 1), 0, w.res);
  const la = 0.06 * (1 - r), ld = 0.06 * r;
  w.sol *= 1 - la; w.arm *= 1 - la; d.soldados *= 1 - ld; d.armas *= 1 - ld;
  if (w.prog >= w.res) endWar(a, 'win');
  else if (w.sol < 1 || w.t >= 120) endWar(a, 'lose');
}
function cycle40(p) {
  const R = rules(p);
  for (const s of p.states) {
    const parts = [];
    for (const k of AREAS) {
      const i = s.inv[k], d = i < R.t1 ? -1 : i < R.t2 ? 1 : 2, eat = Math.min(i, s.dem[k]);
      s.st[k] = cl(s.st[k] + d, 0, 100); s.inv[k] = i - eat; parts.push(`${NAMES[k]} ${d > 0 ? '+' : ''}${d}`);
    }
    newDem(s, R.cm); lg(p, `${s.name}: ${parts.join(', ')}.`);
  }
}
const tax = p => p.states.reduce((g, s) => g + IMP[p.imp][0] * s.eco / 100 * taxM(s) * hf(s), 0);
// Fazenda rende 1,5 mi/min com economia 100 e cresce 30% do crescimento do PIB do estado
const farmInc = s => 1.5 * Math.max(0.7, 1 + 0.3 * (s.eco / 100 - 1));
const farms = p => p.states.reduce((c, s) => { for (const k in s.builds) c += s.builds[k] == 'fazenda' ? farmInc(s) : 3; return c; }, 0);
// Território livre: exige exército em casa, mas é bem mais fácil que invadir o inimigo
const colReq = p => 8 + cells(p) * 1.5;
const adjacent = (s, i) => s.cells.some(c => Math.abs(Math.floor(c / 14) - Math.floor(i / 14)) <= 1 && Math.abs(c % 14 - i % 14) <= 1);
const upkeep = p => (p.soldados + (p.war ? p.war.sol : 0)) * 0.05;
function collect60(p) {
  const g = tax(p), c = farms(p), up = upkeep(p);
  p.caixa = Math.max(0, p.caixa + g + c - up);
  lg(p, `Arrecadação: +R$ ${g.toFixed(1)} (impostos) +R$ ${c.toFixed(1)} (territórios) −R$ ${up.toFixed(1)} (soldos).`);
}
function every300() {
  G.P.forEach(p => p.states.forEach(s => s.eco *= 1 + (IMP[p.imp][1] + (s.st.edu - 50) / 25) / 100));
  G.n++;
  G.rep = { n: G.n, players: G.P.map(p => ({ name: p.name, pib: pib(p), power: power(p), caixa: p.caixa, estados: p.states.length, imp: p.imp })) };
}
function tick() {
  if (G.phase !== 'playing' || !G.P.every(p => p.online)) return;
  G.t++;
  G.P.forEach(warTick);
  if (G.phase !== 'playing') return;
  for (const p of G.P) { if (p.atkCd > 0) p.atkCd--; if (p.colCd > 0) p.colCd--; p.states.forEach(s => { if (s.cd > 0) s.cd--; }); }
  if (G.t % 40 == 0) G.P.forEach(cycle40);
  if (G.t % 60 == 0) G.P.forEach(collect60);
  if (G.t % 300 == 0) every300();
  if (G.t % 10 == 0) { G.hist.push({ t: G.t, eco: G.P.map(p => Math.round(pib(p) * 10) / 10), pow: G.P.map(power) }); if (G.hist.length > 90) G.hist.shift(); }
}

// ---------- Rede ----------
function view(slot) {
  return JSON.stringify({
    phase: G.phase, t: G.t, me: slot, winner: G.winner, glog: G.glog.slice(0, 15), hist: G.hist, rep: G.rep, map: MAP, max: { cells: MAXCELLS, states: MAXSTATES },
    P: G.P.map((p, i) => p && { name: p.name, ready: p.ready, online: p.online, caixa: p.caixa, imp: p.imp, soldados: p.soldados, armas: p.armas, atkCd: p.atkCd, states: p.states, pib: pib(p), power: power(p), rules: rules(p), size: cells(p), inc: tax(p) + farms(p) - upkeep(p), war: p.war, colCd: p.colCd, colReq: colReq(p), log: i === slot ? p.log.slice(0, 20) : [] })
  });
}
function broadcast() { G.P.forEach((p, i) => { if (p && p.ws && p.ws.readyState === 1) p.ws.send(view(i)); }); }

newGame();
const srv = http.createServer((req, res) => {
  fs.readFile(path.join(__dirname, 'public', 'index.html'), (e, d) => {
    if (e) { res.writeHead(500); return res.end('erro'); }
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' }); res.end(d);
  });
});
const wss = new WebSocketServer({ server: srv });
wss.on('connection', ws => {
  let p = null;
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (m.type === 'join') {
      const tok = String(m.token || '').slice(0, 64); if (!tok) return;
      p = G.P.find(x => x && x.token === tok);
      if (!p) {
        const i = G.P.indexOf(null);
        if (i < 0) { ws.send(JSON.stringify({ full: true })); return; }
        p = G.P[i] = newPlayer(tok);
      }
      if (p.ws && p.ws !== ws) try { p.ws.close(); } catch {}
      p.ws = ws; p.online = true;
      if (G.phase === 'lobby' && G.P[0] && G.P[1]) G.phase = 'setup';
      return broadcast();
    }
    if (!p) return;
    if (G.phase === 'setup') setup(p, m);
    else if (G.phase === 'playing') act(p, m);
    else if (G.phase === 'over' && m.type === 'restart') restart();
    broadcast();
  });
  ws.on('close', () => { if (p && p.ws === ws) { p.online = false; broadcast(); } });
});
setInterval(() => { const was = G.phase; for (let i = 0; i < SPEED; i++) tick(); if (was === 'playing') broadcast(); }, 1000);
srv.listen(PORT, '0.0.0.0', () => console.log('Simulador rodando na porta ' + PORT));
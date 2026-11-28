// Simulador de Presidente — servidor para 2 jogadores (Node + WebSocket)
const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const PORT = process.env.PORT || 3000, SPEED = +process.env.SPEED || 1;

const MAP = ["....###.......","..#######.....",".##########...",".###########..",".############.","..###########.","..###########.","...##########.","...#########..","....########..","....#######...",".....######...",".....#####....","......###....."];
const LAND = new Set(); MAP.join('').split('').forEach((c, i) => { if (c == '#') LAND.add(i); });
// Litoral: quadrado de terra que encosta (inclusive na diagonal) em mar/borda do mapa. Só nele dá para construir estação de petróleo
const COAST = new Set([...LAND].filter(i => {
  const r = Math.floor(i / 14), c = i % 14;
  for (let dr = -1; dr <= 1; dr++) for (let dc = -1; dc <= 1; dc++) {
    if (!dr && !dc) continue;
    const rr = r + dr, cc = c + dc;
    if (rr < 0 || rr >= MAP.length || cc < 0 || cc >= 14 || MAP[rr][cc] != '#') return true;
  }
  return false;
}));
const AREAS = ['saude', 'edu', 'seg'], NAMES = { saude: 'saúde', edu: 'educação', seg: 'segurança' };
const IMP = { baixo: [4, 5], medio: [6, 1], alto: [9, -3] };
const MAXCELLS = 20, MAXSTATES = 5;
const COST = { soldado: 2, arma: 5, mina: 24, petroleo: 60, fazenda: 14, fabrica: 40, porto: 50, usina: 55, centro: 70 };
const OIL_INC = 8; // mi/min por estação, multiplicado pelo preço do petróleo e pela pesquisa
// Pesquisas: caras e demoradas; cada nível substitui o multiplicador anterior (não soma)
const TECH = {
  petroleo: { icon: '🛢️', nome: 'Petróleo', niveis: [
    { n: 'Refino avançado', cost: 120, time: 75, mult: 1.25 },
    { n: 'Petroquímica e plástico', cost: 250, time: 150, mult: 1.6 },
    { n: 'Polímeros e combustíveis sintéticos', cost: 500, time: 240, mult: 2.2 }] },
  mina: { icon: '⛏️', nome: 'Minas', niveis: [
    { n: 'Perfuratrizes modernas', cost: 80, time: 60, mult: 1.25 },
    { n: 'Mineração automatizada', cost: 180, time: 120, mult: 1.6 },
    { n: 'Terras raras e eletrônicos', cost: 380, time: 200, mult: 2.2 }] },
  fazenda: { icon: '🌾', nome: 'Fazendas', niveis: [
    { n: 'Irrigação inteligente', cost: 60, time: 45, mult: 1.25 },
    { n: 'Fertilizantes e sementes melhoradas', cost: 140, time: 100, mult: 1.6 },
    { n: 'Agroindústria', cost: 300, time: 170, mult: 2.2 }] },
  fabrica: { icon: '🏭', nome: 'Fábricas', niveis: [
    { n: 'Automação industrial', cost: 90, time: 60, mult: 1.2 },
    { n: 'Linha de montagem robotizada', cost: 200, time: 120, mult: 1.45 },
    { n: 'Indústria 4.0', cost: 420, time: 200, mult: 1.8 }] },
  porto: { icon: '⚓', nome: 'Portos', niveis: [
    { n: 'Guindastes e contêineres', cost: 70, time: 50, mult: 1.3 },
    { n: 'Porto automatizado', cost: 160, time: 110, mult: 1.7 },
    { n: 'Hub logístico global', cost: 340, time: 190, mult: 2.3 }] }
};
const techMult = (p, b) => p.tech[b] ? TECH[b].niveis[p.tech[b] - 1].mult : 1;
const cl = (v, a, b) => Math.max(a, Math.min(b, v));
const clean = s => String(s || '').replace(/[<>&"'\\]/g, '').trim().slice(0, 20);

let G;
function newGame() { G = { phase: 'lobby', t: 0, P: [null, null], winner: null, glog: [], n: 0, rep: null, hist: [], oil: 1, oilPrev: 1, paused: false, rel: 0, trade: false, truce: 0, offer: null, sanc: [false, false] }; }
function newPlayer(token) { return { token, name: '', ready: false, online: false, ws: null, caixa: 50, debt: 0, pauses: 0, imp: 'medio', soldados: 0, armas: 0, atkCd: 0, colCd: 0, war: null, tech: { petroleo: 0, mina: 0, fazenda: 0, fabrica: 0, porto: 0 }, res: null, states: [], sid: 1, log: [] }; }
// Demanda de cada ciclo: sempre de 1 a 3 mi (o tamanho do país encarece os limites, não a demanda)
function newDem(s) { AREAS.forEach(k => s.dem[k] = 1 + Math.floor(Math.random() * 3)); }
function newState(p, name) { const s = { id: p.sid++, name, cells: [], st: { saude: 50, edu: 50, seg: 50 }, inv: { saude: 0, edu: 0, seg: 0 }, emp: 0, pop: 0, sat: 50, dem: {}, auto: { saude: 0, edu: 0, seg: 0 }, eco: 100, ecoN: 0, cd: 0, builds: {} }; newDem(s); return s; }
const pib = p => p.states.reduce((a, s) => a + s.eco, 0);
// Tamanho do país: mais quadrados = mais imposto, mas custos de saúde/educação/segurança/economia maiores
const cells = p => p.states.reduce((a, s) => a + s.cells.length, 0);
const rules = p => { const cm = 1 + 0.08 * Math.max(0, cells(p) - 1); return { cm, cap: Math.ceil(6 * cm), t1: 2 * cm, t2: 5 * cm }; };
const taxM = s => 1 + 0.15 * Math.max(0, s.cells.length - 1);
// Saúde aumenta a arrecadação (×0,5 a ×2); educação aumenta o crescimento e o retorno do investimento na economia
const hf = s => Math.max(0.5, 1 + 0.02 * (s.st.saude - 50));
const ECO_GAIN = 0.08;
// ---------- População, desemprego, satisfação, dívida ----------
const IMP_SAT = { baixo: 5, medio: 0, alto: -25 };
const nBuilds = s => Object.keys(s.builds).length;
// Desemprego: cai com PIB por quadrado, construções (empregos) e educação; sobe se a população cresce mais que a economia
const unemp = s => cl(20 - s.eco / Math.max(1, s.cells.length) / 10 - nBuilds(s) * 1.5 - (s.emp || 0) * 1.5 - (s.st.edu - 50) / 10 + (s.pop / (500 * Math.max(1, s.cells.length)) - 1) * 10, 2, 40);
// Fator econômico sobre o imposto: emprego, satisfação e população (neutro nos valores iniciais)
const econF = s => (1 - unemp(s) / 100) / 0.85 * (0.5 + s.sat / 100) * ((s.pop / (500 * Math.max(1, s.cells.length))) || 1);
const debtCap = p => 150 + pib(p) * 0.5;
function popTick(p) {
  const pr = Math.min(15, p.debt / Math.max(1, pib(p)) * 10);
  for (const s of p.states) {
    const tgt = cl(50 + (s.st.saude - 50) * 0.3 + (s.st.edu - 50) * 0.2 + (s.st.seg - 50) * 0.1 + IMP_SAT[p.imp] - unemp(s) + 10 - pr - Math.max(0, infl(p) - 6) * 0.5 - (p.crisis > 0 ? 10 : 0), 0, 100);
    s.sat += (tgt - s.sat) * 0.15;
    if (p.crisis > 0 && s.emp > 0 && Math.random() < 0.12 * (divers(p) >= 3 ? 0.5 : 1)) { s.emp--; lg(p, `🏢 ${s.name}: uma empresa faliu na crise (${s.emp} restantes).`); }
    s.pop *= 1 + (s.sat < 30 ? -0.003 : 0.004 * (0.5 + s.st.saude / 100)); // satisfação baixa = emigração
    if (s.sat < 25 && !s.warned) { s.warned = true; lg(p, `⚠️ ${s.name}: população insatisfeita (${Math.round(s.sat)}/100).`); } else if (s.sat >= 35) s.warned = false;
  }
}
const power = p => p.soldados + Math.min(p.armas, p.soldados) * 4;
const lg = (p, t) => { p.log.unshift(t); p.log.length = Math.min(p.log.length, 30); };
const gl = t => { G.glog.unshift(t); G.glog.length = Math.min(G.glog.length, 60); };
function owner(cell) { for (const p of G.P) if (p) for (const s of p.states) if (s.cells.includes(cell)) return { p, s }; return null; }
function restart() {
  Object.assign(G, { rel: 0, trade: false, truce: 0, offer: null, sanc: [false, false], paused: false, t: 0, winner: null, glog: [], n: 0, rep: null, hist: [], oil: 1, oilPrev: 1 });
  G.P.forEach(p => p && Object.assign(p, { ready: false, crisis: 0, debt: 0, pauses: 0, caixa: 50, imp: 'medio', soldados: 0, armas: 0, atkCd: 0, colCd: 0, war: null, tech: { petroleo: 0, mina: 0, fazenda: 0, fabrica: 0, porto: 0 }, res: null, states: [], sid: 1, log: [] }));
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
      if (!s || !LAND.has(m.cell) || COAST.has(m.cell)) break; // litoral não pode ser escolhido na montagem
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
      if (G.P.every(q => q && q.ready)) { G.phase = 'playing'; G.P.forEach(q => q.states.forEach(s => s.pop = 500 * s.cells.length)); gl('🏁 O jogo começou!'); }
    }
  }
}

// ---------- Jogo ----------
function act(p, m) {
  if (m.type === 'pause') {
    if (G.paused) { G.paused = false; gl(`▶️ ${p.name} retomou o jogo.`); }
    else if (p.pauses < 3) { p.pauses++; G.paused = true; gl(`⏸️ ${p.name} pausou o jogo (${p.pauses}/3).`); saveGame(); }
    return;
  }
  if (G.paused) return;
  if (m.type === 'attack') return startWar(p, m.stateId, m.pct);
  if (m.type === 'retreat') return p.war && endWar(p, 'retreat');
  const s = p.states.find(x => x.id === m.stateId);
  switch (m.type) {
    case 'inv': if (s && AREAS.includes(m.area) && p.caixa >= 1 && s.inv[m.area] < rules(p).cap) { p.caixa--; s.inv[m.area]++; } break;
    case 'imp': if (IMP[m.imp]) p.imp = m.imp; break;
    case 'eco': { if (!s) break; const c = Math.round((5 + s.ecoN * 0.6) * rules(p).cm); if (s.cd <= 0 && p.caixa >= c) { const g = ECO_GAIN * (0.5 + s.st.edu / 100) / (1 + 0.12 * s.ecoN); p.caixa -= c; s.eco *= 1 + g; s.ecoN++; s.cd = 60; lg(p, `${s.name}: economia +${(g * 100).toFixed(1).replace('.', ',')}% (R$ ${c} mi).`); } break; }
    case 'build': {
      const c = COST[m.t];
      if (!s || !['mina', 'fazenda', 'petroleo', 'fabrica', 'porto', 'usina', 'centro'].includes(m.t) || (m.t == 'petroleo' || m.t == 'porto') !== COAST.has(m.cell) || !s.cells.includes(m.cell) || s.builds[m.cell] || p.caixa < c) break;
      p.caixa -= c; s.builds[m.cell] = m.t; lg(p, `${s.name}: construiu ${m.t} (−R$ ${c} mi).`); break;
    }
    case 'colonize': {
      if (!s || !LAND.has(m.cell) || owner(m.cell) || !adjacent(s, m.cell) || p.colCd > 0 || power(p) < colReq(p)) break;
      p.colCd = 10; p.soldados = Math.max(0, p.soldados - (1 + Math.floor(p.soldados * 0.03)));
      s.cells.push(m.cell); s.pop += 500; lg(p, `${s.name}: ocupou território livre (agora ${s.cells.length} quadrados).`);
      gl(`🌱 ${p.name} ocupou um território livre para ${s.name}.`); break;
    }
    case 'research': {
      const T = TECH[m.branch]; if (!T || p.res || p.tech[m.branch] >= 3) break;
      const N = T.niveis[p.tech[m.branch]];
      if (p.caixa < N.cost || !p.states.some(st => Object.values(st.builds).includes(m.branch))) break;
      p.caixa -= N.cost; p.res = { branch: m.branch, level: p.tech[m.branch] + 1, prog: 0, time: N.time, cost: N.cost };
      lg(p, `🔬 Pesquisa iniciada: ${N.n} (−R$ ${N.cost} mi).`); gl(`🔬 ${p.name} iniciou a pesquisa "${N.n}".`); break;
    }
    case 'loan': if (p.debt + 50 <= debtCap(p)) { p.debt += 50; p.caixa += 50; lg(p, '🏦 Empréstimo de R$ 50 mi (juros de 2%/min).'); } break;
    case 'repay': { const a = Math.min(50, p.debt, Math.floor(p.caixa)); if (a > 0) { p.debt -= a; p.caixa -= a; lg(p, `🏦 Pagou R$ ${a} mi da dívida.`); } break; }
    case 'offer': {
      const k = m.kind; if (!['trade', 'truce'].includes(k) || G.offer || (k == 'trade' && G.trade)) break;
      G.offer = { from: G.P.indexOf(p), kind: k, t: G.t }; gl(`📨 ${p.name} propôs ${k == 'trade' ? 'um acordo comercial' : 'um cessar-fogo de 3 min'}.`); break;
    }
    case 'answer': {
      const o = G.offer; if (!o || o.from === G.P.indexOf(p)) break; G.offer = null;
      if (!m.yes) { G.rel = Math.max(-100, G.rel - 5); gl(`❌ ${p.name} recusou a proposta.`); break; }
      if (o.kind == 'trade') { G.trade = true; G.sanc = [false, false]; G.rel = Math.min(100, G.rel + 15); gl('🤝 Acordo comercial firmado.'); }
      else { G.truce = G.t + 180; G.rel = Math.min(100, G.rel + 10); G.P.forEach(q => q.war && endWar(q, 'retreat')); gl('🕊️ Cessar-fogo de 3 minutos.'); }
      break;
    }
    case 'cancelTrade': if (G.trade) { G.trade = false; G.rel = Math.max(-100, G.rel - 10); gl(`📉 ${p.name} rompeu o acordo comercial.`); } break;
    case 'sanction': {
      const i = G.P.indexOf(p); G.sanc[i] = !G.sanc[i];
      if (G.sanc[i]) { G.trade = false; G.rel = Math.max(-100, G.rel - 20); }
      gl(`${G.sanc[i] ? '🚫' : '✅'} ${p.name} ${G.sanc[i] ? 'impôs sanções a' : 'levantou as sanções contra'} ${foe(p).name}.`); break;
    }
    case 'company': {
      if (!s) break; const n = s.emp || 0, c = Math.round(30 * (1 + 0.4 * n) * rules(p).cm);
      if (n >= 5 || p.caixa < c) break;
      p.caixa -= c; s.emp = n + 1; lg(p, `🏢 ${s.name}: nova empresa (${s.emp}/5, −R$ ${c} mi).`); break;
    }
    case 'demolish': {
      const t = s && s.builds[m.cell]; if (!t) break;
      const r = Math.floor(COST[t] / 2); delete s.builds[m.cell]; p.caixa += r;
      lg(p, `${s.name}: demoliu ${t} (+R$ ${r} mi).`); break;
    }
    case 'cancelRes': if (p.res) { p.caixa += Math.floor(p.res.cost / 2); p.res = null; } break;
    case 'auto': if (s && AREAS.includes(m.area) && [0, 1, 2, 3].includes(m.level)) { s.auto[m.area] = m.level; autoFill(p); } break;
    case 'buy': {
      const q = m.qty == 10 ? 10 : 1, c = COST[m.what];
      if ((m.what == 'soldado' || m.what == 'arma') && p.caixa >= c * q) { p.caixa -= c * q; p[m.what == 'soldado' ? 'soldados' : 'armas'] += q; }
      break;
    }
  }
}
const sold = (sol, arm) => sol + Math.min(arm, sol) * 4;
const foe = a => G.P[1 - G.P.indexOf(a)];
const defense = (d, s) => sold(d.soldados, d.armas) * (1 + s.st.seg / 100) * 1.1 + 5 + s.cells.length * 3;
const resist = s => 60 + s.cells.length * 20;
function startWar(a, tid, pct) {
  const d = foe(a), s = d.states.find(x => x.id === tid);
  if (!s || a.war || a.atkCd > 0 || G.t < G.truce) return;
  pct = [25, 50, 100].includes(pct) ? pct : 50;
  const sol = Math.floor(a.soldados * pct / 100), arm = Math.floor(a.armas * pct / 100);
  if (sol < 5) return;
  a.soldados -= sol; a.armas -= arm;
  a.war = { sid: tid, name: s.name, sol, arm, prog: 0, res: resist(s), t: 0, A: 0, D: 0 };
  G.trade = false; G.rel = Math.max(-100, G.rel - 40);
  gl(`🚀 ${a.name} invadiu ${s.name}, de ${d.name}, com ${sol} soldados e ${arm} armas!`);
}
function endWar(a, how) {
  const w = a.war, d = foe(a), s = d.states.find(x => x.id === w.sid);
  a.soldados += w.sol; a.armas += w.arm; a.war = null; a.atkCd = 30;
  if (how === 'win' && s) {
    d.states.splice(d.states.indexOf(s), 1); s.id = a.sid++;
    AREAS.forEach(k => { s.st[k] = Math.floor(s.st[k] * .7); s.inv[k] = 0; s.auto[k] = 0; });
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
// Investimento automático: 1 = manter (igual à demanda), 2 = subir 1 (demanda + 2), 3 = subir 2 (demanda + 3)
const AUTO_EXTRA = [0, 0, 2, 3];
function autoFill(p) {
  const cap = rules(p).cap;
  for (const s of p.states) for (const k of AREAS) {
    const L = s.auto[k]; if (!L) continue;
    const need = Math.min(Math.min(cap, s.dem[k] + AUTO_EXTRA[L]) - s.inv[k], Math.floor(p.caixa));
    if (need > 0) { p.caixa -= need; s.inv[k] += need; }
  }
}
function cycle40(p) {
  const R = rules(p);
  for (const s of p.states) {
    const parts = [];
    for (const k of AREAS) {
      // Regra do ciclo: investido < demanda = −1 · igual ou +1 = fica · +2 = +1 · +3 ou mais = +2
      const i = s.inv[k], df = i - s.dem[k], d = df < 0 ? -1 : df < 2 ? 0 : df < 3 ? 1 : 2;
      s.st[k] = cl(s.st[k] + d, 0, 100); s.inv[k] = 0; parts.push(`${NAMES[k]} ${i}/${s.dem[k]} mi → ${d > 0 ? '+' : ''}${d}`);
    }
    newDem(s, R.cm); lg(p, `${s.name}: ${parts.join(', ')}.`);
  }
}
const taxBase = p => p.states.reduce((g, s) => g + IMP[p.imp][0] * s.eco / 100 * taxM(s) * hf(s) * econF(s), 0);
// Diversificação (tipos de construção), inflação, crise, sanções e acordo comercial
const divers = p => new Set(p.states.flatMap(s => Object.values(s.builds))).size;
const infl = p => cl(2 + 25 * p.debt / Math.max(1, pib(p)), 2, 30);
const tax = p => taxBase(p) * (1 + 0.04 * Math.min(divers(p), 4)) * (1 - Math.max(0, infl(p) - 4) / 100) * ((p.crisis || 0) > 0 ? 0.7 + 0.06 * Math.min(divers(p), 4) : 1) * (G.sanc[1 - G.P.indexOf(p)] ? 0.9 : 1) * (G.trade ? 1.08 : 1);
// Fazenda rende 1,5 mi/min com economia 100 e cresce 30% do crescimento do PIB do estado
const farmInc = s => 2 * Math.max(0.7, 1 + 0.3 * (s.eco / 100 - 1));
const farmsBy = p => {
  const o = { mina: 0, fazenda: 0, petroleo: 0, fabrica: 0, porto: 0, usina: 0, centro: 0, emp: 0 };
  for (const s of p.states) {
    const vals = Object.values(s.builds), um = 1 + 0.15 * Math.min(2, vals.filter(x => x == 'usina').length); // usinas: +10% (até +20%) nas construções produtivas do estado
    const satF = 0.7 + 0.3 * Math.min(1, s.sat / 50); // satisfação baixa reduz a produção (até −30%)
    // Empresas: rendem mais com educação e população; acordo comercial ajuda, sanções e imposto alto atrapalham
    o.emp += (s.emp || 0) * 2.5 * (0.5 + s.st.edu / 100) * Math.min(1.5, s.pop / (500 * Math.max(1, s.cells.length)) || 1) * (G.trade ? 1.25 : 1) * (G.sanc[1 - G.P.indexOf(p)] ? 0.75 : 1) * ({ baixo: 1.1, medio: 1, alto: 0.85 })[p.imp] * satF;
    for (const t of vals) {
      let v = t == 'fazenda' ? farmInc(s) : t == 'petroleo' ? OIL_INC * G.oil : t == 'fabrica' ? 3 + Math.min(6, vals.filter(x => x == 'mina' || x == 'fazenda').length) : t == 'porto' ? 4 + (G.trade ? 4 : 0) : t == 'usina' ? 3 : t == 'centro' ? 1 : 3;
      if (t == 'mina' || t == 'fazenda' || t == 'fabrica') v *= um;
      o[t] += v * techMult(p, t) * satF;
    }
  }
  return o;
};
const farms = p => Object.values(farmsBy(p)).reduce((a, b) => a + b, 0);
// Pesquisa: a educação média acelera (×0,5 a ×1,5)
function researchTick(p) {
  const r = p.res; if (!r) return;
  r.prog += cl(1 + (p.states.reduce((a, s) => a + s.st.edu, 0) / Math.max(1, p.states.length) - 50) / 200, 0.5, 1.5) * (1 + 0.2 * Math.min(3, p.states.reduce((a, s) => a + Object.values(s.builds).filter(x => x == 'centro').length, 0)));
  if (r.prog >= r.time) {
    const N = TECH[r.branch].niveis[r.level - 1]; p.tech[r.branch] = r.level; p.res = null;
    lg(p, `🔬 Pesquisa concluída: ${N.n} (rende ×${N.mult}).`); gl(`🔬 ${p.name} concluiu "${N.n}"!`);
  }
}
// Território livre: exige exército em casa, mas é bem mais fácil que invadir o inimigo
const colReq = p => 8 + cells(p) * 1.5;
const adjacent = (s, i) => s.cells.some(c => Math.abs(Math.floor(c / 14) - Math.floor(i / 14)) <= 1 && Math.abs(c % 14 - i % 14) <= 1);
const upkeep = p => (p.soldados + (p.war ? p.war.sol : 0)) * 0.1 + (p.armas + (p.war ? p.war.arm : 0)) * 0.03;
function collect60(p) {
  const g = tax(p), c = farms(p), up = upkeep(p), jr = p.debt * 0.02;
  p.caixa = Math.max(0, p.caixa + g + c - up - jr); popTick(p);
  lg(p, `Arrecadação: +R$ ${g.toFixed(1)} (impostos) +R$ ${c.toFixed(1)} (territórios) −R$ ${up.toFixed(1)} (soldos)${jr ? ` −R$ ${jr.toFixed(1)} (juros)` : ''}.`);
}
function every300() {
  G.P.forEach(p => {
    const r = (p.debt / Math.max(1, pib(p)) > 0.4 ? 0.4 : 0.15) * (divers(p) >= 3 ? 0.4 : 1);
    if (!(p.crisis > 0) && Math.random() < r) { p.crisis = 120; gl(`📉 Crise econômica em ${p.name}! Arrecadação em queda por 2 min.`); lg(p, '📉 Crise econômica: arrecadação reduzida por 2 min. Diversificar e reduzir a dívida ajuda.'); }
  });
  G.P.forEach(p => p.states.forEach(s => s.eco *= 1 + (IMP[p.imp][1] + (s.st.edu - 50) / 6) / 100));
  G.n++;
  G.rep = { n: G.n, players: G.P.map(p => ({ name: p.name, pib: pib(p), power: power(p), caixa: p.caixa, estados: p.states.length, imp: p.imp })) };
}
function tick() {
  if (G.phase !== 'playing' || G.paused || !G.P.every(p => p.online)) return;
  G.t++;
  if (G.t % 30 == 0) saveGame();
  if (G.offer && G.t - G.offer.t > 60) G.offer = null;
  if (G.t % 60 == 0) G.rel = cl(G.rel + (G.trade ? 2 : 0) - (G.sanc[0] || G.sanc[1] ? 2 : 0) + (G.t < G.truce ? 1 : 0), -100, 100);
  G.P.forEach(warTick);
  G.P.forEach(researchTick);
  if (G.phase !== 'playing') return;
  for (const p of G.P) { if (p.atkCd > 0) p.atkCd--; if (p.crisis > 0) p.crisis--; if (p.colCd > 0) p.colCd--; p.states.forEach(s => { if (s.cd > 0) s.cd--; }); }
  if (G.t % 60 == 30) { G.oilPrev = G.oil; G.oil = Math.round(cl(G.oil + (Math.random() - 0.5) * 0.4, 0.6, 1.6) * 100) / 100; if (Math.abs(G.oil - G.oilPrev) >= 0.15) gl(`🛢️ Preço do petróleo ${G.oil > G.oilPrev ? 'subiu' : 'caiu'}: ×${G.oil.toFixed(2)}`); }
  if (G.t % 5 == 0) G.P.forEach(autoFill);
  if (G.t % 40 == 0) { G.P.forEach(autoFill); G.P.forEach(cycle40); G.P.forEach(autoFill); }
  if (G.t % 60 == 0) G.P.forEach(collect60);
  if (G.t % 300 == 0) every300();
  if (G.t % 10 == 0) { G.hist.push({ t: G.t, eco: G.P.map(p => Math.round(pib(p) * 10) / 10), pow: G.P.map(power) }); if (G.hist.length > 90) G.hist.shift(); }
}

// ---------- Rede ----------
function view(slot) {
  return JSON.stringify({
    ver: 'r7', phase: G.phase, paused: G.paused, dip: { rel: cl(G.rel, -100, 100), trade: G.trade, truce: G.truce, offer: G.offer, sanc: G.sanc }, t: G.t, me: slot, coast: [...COAST], TECH, oil: G.oil, oilPrev: G.oilPrev, winner: G.winner, glog: G.glog.slice(0, 15), hist: G.hist, rep: G.rep, map: MAP, max: { cells: MAXCELLS, states: MAXSTATES },
    P: G.P.map((p, i) => p && { name: p.name, ready: p.ready, online: p.online, caixa: p.caixa, imp: p.imp, soldados: p.soldados, armas: p.armas, atkCd: p.atkCd, bud: { tax: tax(p), by: farmsBy(p), up: upkeep(p), jr: p.debt * 0.02 }, debt: p.debt, infl: infl(p), crisis: p.crisis || 0, div: divers(p), debtCap: debtCap(p), pauses: p.pauses, states: p.states.map(s => ({ ...s, unemp: unemp(s), fx: econF(s) })), pib: pib(p), power: power(p), rules: rules(p), size: cells(p), inc: tax(p) + farms(p) - upkeep(p) - p.debt * 0.02, war: p.war, tech: p.tech, res: p.res, colCd: p.colCd, colReq: colReq(p), log: i === slot ? p.log.slice(0, 20) : [] })
  });
}
function broadcast() { G.P.forEach((p, i) => { if (p && p.ws && p.ws.readyState === 1) p.ws.send(view(i)); }); }

// ---------- Persistência ----------
const SAVE = path.join(__dirname, 'save.json');
function saveGame() { try { fs.writeFileSync(SAVE, JSON.stringify(G, (k, v) => k === 'ws' ? undefined : v)); } catch (e) { console.log('falha ao salvar', e.message); } }
function loadGame() {
  try {
    G = Object.assign({ rel: 0, trade: false, truce: 0, offer: null, sanc: [false, false] }, JSON.parse(fs.readFileSync(SAVE, 'utf8')));
    G.P.forEach(p => { if (p) { p.online = false; p.ws = null; p.tech = Object.assign({ petroleo: 0, mina: 0, fazenda: 0, fabrica: 0, porto: 0 }, p.tech); } });
    if (G.phase === 'playing') { G.paused = true; gl('💾 Partida restaurada do último salvamento (pausada).'); }
    console.log('Partida carregada de save.json');
  } catch { newGame(); }
}
function dropPlayer(i) {
  const nm = (G.P[i] && G.P[i].name) || 'Jogador', o = G.P[1 - i];
  G.P[i] = null;
  if (o) { restart(); gl(`🚪 ${nm} abandonou a partida. A sala voltou ao início.`); broadcast(); } else newGame();
  saveGame();
}
loadGame();
const srv = http.createServer((req, res) => {
  fs.readFile(path.join(__dirname, 'public', 'index.html'), (e, d) => {
    if (e) { res.writeHead(500); return res.end('erro'); }
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' }); res.end(d);
  });
});
const wss = new WebSocketServer({ server: srv });
wss.on('connection', ws => {
  let p = null;
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (m.type === 'peek') {
      const q = G.P.find(x => x && x.token === String(m.token || ''));
      ws.send(JSON.stringify({ resume: q ? { name: q.name, phase: G.phase, t: G.t, online: q.online, opName: (foe(q) || {}).name || '' } : null }));
      return;
    }
    if (m.type === 'abandon') {
      const i = G.P.findIndex(x => x && x.token === String(m.token || ''));
      if (i >= 0) dropPlayer(i);
      p = null; ws.send(JSON.stringify({ abandoned: true }));
      return;
    }
    if (m.type === 'claim') { // assumir a vaga de um jogador desconectado
      const q = G.P[m.slot | 0], t = String(m.token || '').slice(0, 64);
      if (q && !q.online && t) q.token = t;
      return;
    }
    if (m.type === 'resetRoom') { // só com todos desconectados
      if (!G.P.some(x => x && x.online)) { newGame(); saveGame(); }
      ws.send(JSON.stringify({ abandoned: true })); return;
    }
    if (m.type === 'join') {
      const tok = String(m.token || '').slice(0, 64); if (!tok) return;
      p = G.P.find(x => x && x.token === tok);
      if (!p) {
        const i = G.P.indexOf(null);
        if (i < 0) { ws.send(JSON.stringify({ full: true, slots: G.P.map((x, k) => ({ i: k, name: x.name, online: x.online })) })); return; }
        p = G.P[i] = newPlayer(tok);
      }
      if (p.ws && p.ws !== ws) try { p.ws.send(JSON.stringify({ kicked: true })); p.ws.close(); } catch {}
      p.ws = ws; p.online = true; if (G.phase === 'playing' && G.P.every(q => q && q.online) && G.t > 0 && !G.paused) gl(`🔌 ${p.name || 'Jogador'} reconectou.`);
      if (G.phase === 'lobby' && G.P[0] && G.P[1]) G.phase = 'setup';
      return broadcast();
    }
    if (!p) return;
    if (G.phase === 'setup') setup(p, m);
    else if (G.phase === 'playing') act(p, m);
    else if (G.phase === 'over' && m.type === 'restart') restart();
    broadcast();
  });
  ws.on('close', () => { if (p && p.ws === ws) { p.online = false; if (G.phase === 'playing') saveGame(); broadcast(); } });
});
setInterval(() => { const was = G.phase; for (let i = 0; i < SPEED; i++) tick(); if (was === 'playing') broadcast(); }, 1000);
srv.listen(PORT, '0.0.0.0', () => console.log('Simulador r7 rodando na porta ' + PORT + ' (' + Object.keys(TECH).length + ' ramos de pesquisa)'));
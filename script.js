/* ==========================================================
   PATTERN RECOGNITION SYSTEM: Regular Expression -> DFA
   Symbols: letters a-z and digits 0-9 (the alphabet is detected from
   the expression).  Operators:  +  union (or),  *  star (zero or more),
   ( )  grouping,  and implicit concatenation.

   Pipeline: validate -> add "." -> postfix -> Thompson NFA
             -> subset construction -> DFA minimization -> SVG
   ========================================================== */

const STEP_MS = 700, MAX_DFA_STATES = 120, MAX_HW_STATES = 32, MAX_HW_SYMBOLS = 8, R = 34, GAP_X = 170, GAP_Y = 125;
const EPS = "ε", NS = "http://www.w3.org/2000/svg";
const $ = id => document.getElementById(id);
const sleep = ms => new Promise(r => setTimeout(r, ms));

const regexInput = $("regexInput"), generateBtn = $("generateBtn"), regexError = $("regexError");
const inputField = $("binaryInput"), runBtn = $("submitBtn"), resetBtn = $("resetBtn"), errorEl = $("inputError");
const tapeEl = $("tape"), stateEl = $("currentState"), messageEl = $("animationMessage"), resultEl = $("result");
const svg = $("dfaDiagram"), tableBody = $("transitionBody");

let runId = 0, currentDFA = null, currentPaths = {};

/* ---------- 1. validate + tokenize (clear, positioned errors) ---------- */
class RegexError extends Error {}
const fail = m => { throw new RegexError(m); };

function tokenize(src) {
  if (!src) fail("Please enter a regular expression.");
  const toks = []; let depth = 0, prev = "start";
  [...src].forEach((c, i) => {
    const pos = i + 1;
    if (/[a-z0-9]/.test(c)) { toks.push({ t: "sym", v: c }); prev = "sym"; }
    else if (c === "(") { depth++; toks.push({ t: "(", v: c }); prev = "("; }
    else if (c === ")") {
      if (depth === 0) fail(`Unmatched ")" at position ${pos}.`);
      if (prev === "(") fail(`Empty parentheses at position ${pos}.`);
      if (prev === "or") fail(`Missing operand before ")" at position ${pos}.`);
      depth--; toks.push({ t: ")", v: c }); prev = ")";
    } else if (c === "*") {
      if (["start", "(", "or"].includes(prev)) fail(`"*" at position ${pos} has nothing to repeat.`);
      toks.push({ t: "star", v: c }); prev = "star";
    } else if (c === "+") {
      if (["start", "(", "or"].includes(prev)) fail(`"+" at position ${pos} is missing its left operand.`);
      toks.push({ t: "or", v: c }); prev = "or";
    } else fail(`Invalid character "${c}" at position ${pos}. Use letters a–z, digits 0–9, + (or), * (star) and parentheses.`);
  });
  if (depth > 0) fail(`Missing ")": ${depth} "(" ${depth > 1 ? "are" : "is"} never closed.`);
  if (prev === "or") fail(`The expression cannot end with "+".`);
  return toks;
}

/* ---------- 2. explicit concatenation ---------- */
function addConcat(toks) {
  const out = [];
  toks.forEach((tk, i) => {
    const p = toks[i - 1];
    if (p && ["sym", ")", "star"].includes(p.t) && ["sym", "("].includes(tk.t)) out.push({ t: "cat", v: "." });
    out.push(tk);
  });
  return out;
}

/* ---------- 3. infix -> postfix (shunting yard) ---------- */
function toPostfix(toks) {
  const out = [], st = [], prec = { "+": 1, ".": 2 };
  for (const tk of toks) {
    if (tk.t === "sym" || tk.t === "star") out.push(tk);
    else if (tk.t === "(") st.push(tk);
    else if (tk.t === ")") { while (st[st.length - 1].t !== "(") out.push(st.pop()); st.pop(); }
    else {
      while (st.length && st[st.length - 1].t !== "(" && prec[st[st.length - 1].v] >= prec[tk.v]) out.push(st.pop());
      st.push(tk);
    }
  }
  while (st.length) out.push(st.pop());
  return out;
}

/* ---------- 4. Thompson's construction -> NFA ---------- */
function buildNFA(post) {
  let n = 0; const trans = [], stack = [];
  const add = (from, to, sym) => trans.push({ from, to, sym });
  for (const tk of post) {
    if (tk.t === "sym") { const s = n++, e = n++; add(s, e, tk.v); stack.push({ s, e }); }
    else if (tk.t === "star") {
      const a = stack.pop(), s = n++, e = n++;
      add(s, a.s, EPS); add(s, e, EPS); add(a.e, a.s, EPS); add(a.e, e, EPS); stack.push({ s, e });
    } else if (tk.t === "cat") {
      const b = stack.pop(), a = stack.pop(); add(a.e, b.s, EPS); stack.push({ s: a.s, e: b.e });
    } else {                                                   // union
      const b = stack.pop(), a = stack.pop(), s = n++, e = n++;
      add(s, a.s, EPS); add(s, b.s, EPS); add(a.e, e, EPS); add(b.e, e, EPS); stack.push({ s, e });
    }
  }
  const f = stack.pop();
  return { start: f.s, accept: f.e, trans, count: n };
}

/* ---------- 5. subset construction (complete DFA over the expression's alphabet) ---------- */
function closure(nfa, set) {
  const seen = new Set(set), stack = [...set];
  while (stack.length) {
    const s = stack.pop();
    nfa.trans.forEach(t => { if (t.from === s && t.sym === EPS && !seen.has(t.to)) { seen.add(t.to); stack.push(t.to); } });
  }
  return [...seen].sort((a, b) => a - b);
}
const move = (nfa, set, sym) => [...new Set(nfa.trans.filter(t => t.sym === sym && set.includes(t.from)).map(t => t.to))];

function subsetConstruction(nfa, alphabet) {
  const key = s => s.join(","), first = closure(nfa, [nfa.start]);
  const ids = new Map([[key(first), 0]]), sets = [first], next = [];
  for (let i = 0; i < sets.length; i++) {
    if (sets.length > MAX_DFA_STATES) fail("This expression produces too many DFA states. Try a simpler one.");
    next[i] = alphabet.map(sym => {
      const c = closure(nfa, move(nfa, sets[i], sym)), k = key(c);
      if (!ids.has(k)) { ids.set(k, sets.length); sets.push(c); }
      return ids.get(k);
    });
  }
  const acc = new Set(); sets.forEach((s, i) => { if (s.includes(nfa.accept)) acc.add(i); });
  return { n: sets.length, start: 0, next, acc, alphabet };
}

/* ---------- 6. minimization (partition refinement) + BFS renaming ---------- */
function minimize(d) {
  let cls = d.next.map((_, i) => d.acc.has(i) ? 1 : 0), count = new Set(cls).size;
  for (;;) {
    const sig = new Map();
    const nc = cls.map((c, i) => { const k = c + "|" + d.next[i].map(t => cls[t]).join(","); if (!sig.has(k)) sig.set(k, sig.size); return sig.get(k); });
    cls = nc; if (sig.size === count) break; count = sig.size;
  }
  const rep = new Map(); cls.forEach((c, i) => { if (!rep.has(c)) rep.set(c, i); });
  const order = new Map([[cls[d.start], 0]]), queue = [cls[d.start]];
  while (queue.length) {
    const c = queue.shift();
    d.next[rep.get(c)].forEach(t => { const tc = cls[t]; if (!order.has(tc)) { order.set(tc, order.size); queue.push(tc); } });
  }
  const states = Array.from({ length: order.size }, (_, i) => "q" + i), transitions = {}, accepting = new Set();
  order.forEach((idx, c) => {
    const r = rep.get(c); transitions["q" + idx] = {};
    d.alphabet.forEach((sym, k) => { transitions["q" + idx][sym] = "q" + order.get(cls[d.next[r][k]]); });
    if (d.acc.has(r)) accepting.add("q" + idx);
  });
  return { start: "q0", states, transitions, accepting, alphabet: d.alphabet };
}

/** Full pipeline. Throws RegexError with a readable message. */
function compile(src) {
  const toks = tokenize(src.replace(/\s/g, "").toLowerCase());
  const alphabet = [...new Set(toks.filter(t => t.t === "sym").map(t => t.v))].sort();
  const nfa = buildNFA(toPostfix(addConcat(toks))), raw = subsetConstruction(nfa, alphabet), dfa = minimize(raw);
  return { nfa, raw, dfa };
}
function simulate(dfa, str) {
  let s = dfa.start; for (const b of str) s = dfa.transitions[s][b];
  return { final: s, accepted: dfa.accepting.has(s) };
}

/* ---------- 7. SVG diagram (layered layout, curved edges) ---------- */
const svgEl = (tag, attrs = {}) => { const e = document.createElementNS(NS, tag); for (const k in attrs) e.setAttribute(k, attrs[k]); return e; };
const unit = (dx, dy) => { const l = Math.hypot(dx, dy) || 1; return [dx / l, dy / l]; };

function drawDFA(dfa) {
  svg.innerHTML = ""; currentPaths = {};
  const defs = svgEl("defs"), mk = svgEl("marker", { id: "arrow", markerWidth: 10, markerHeight: 10, refX: 8, refY: 3, orient: "auto" });
  mk.appendChild(svgEl("path", { d: "M0,0 L0,6 L9,3 Z", class: "arrowhead", fill: "#6b7280" })); defs.appendChild(mk); svg.appendChild(defs);

  // BFS depth = column, position inside the column = row
  const level = { [dfa.start]: 0 }, queue = [dfa.start], cols = {};
  while (queue.length) { const a = queue.shift(); dfa.alphabet.forEach(s => { const b = dfa.transitions[a][s]; if (!(b in level)) { level[b] = level[a] + 1; queue.push(b); } }); }
  dfa.states.forEach(s => (cols[level[s]] ??= []).push(s));
  const pos = {};
  Object.entries(cols).forEach(([l, list]) => list.forEach((s, i) => { pos[s] = { x: 110 + l * GAP_X, y: (i - (list.length - 1) / 2) * GAP_Y }; }));

  const xs = Object.values(pos).map(p => p.x), ys = Object.values(pos).map(p => p.y);
  const minX = Math.min(...xs) - 120, maxX = Math.max(...xs) + 90, minY = Math.min(...ys) - 150, maxY = Math.max(...ys) + 150;
  const w = Math.max(maxX - minX, 700), h = Math.max(maxY - minY, 360), cx = (minX + maxX) / 2, cy = (minY + maxY) / 2;
  svg.setAttribute("viewBox", `${cx - w / 2} ${cy - h / 2} ${w} ${h}`);
  svg.style.minWidth = Math.round(w * 0.6) + "px";          // phones: scroll sideways instead of shrinking

  // start arrow
  const f = pos[dfa.start];
  svg.appendChild(svgEl("path", { d: `M ${f.x - R - 52} ${f.y} L ${f.x - R - 3} ${f.y}`, class: "transition", "marker-end": "url(#arrow)" }));
  const st = svgEl("text", { x: f.x - R - 30, y: f.y - 14, class: "tag" }); st.textContent = "start"; svg.appendChild(st);

  // merge "0" and "1" edges that share the same source and target
  const edges = {};
  dfa.states.forEach(a => dfa.alphabet.forEach(sym => { const b = dfa.transitions[a][sym], k = a + "-" + b; (edges[k] ??= { from: a, to: b, syms: [] }).syms.push(sym); }));

  Object.entries(edges).forEach(([pair, e]) => {
    const a = pos[e.from], b = pos[e.to]; let d, lx, ly;
    if (e.from === e.to) {
      d = `M${a.x - .6 * R} ${a.y - .8 * R} C${a.x - 1.4 * R} ${a.y - 2.8 * R} ${a.x + 1.4 * R} ${a.y - 2.8 * R} ${a.x + .6 * R} ${a.y - .8 * R}`;
      lx = a.x; ly = a.y - 2.3 * R - 10;
    } else {
      const dx = b.x - a.x, dy = b.y - a.y, len = Math.hypot(dx, dy), nx = dy / len, ny = -dx / len;
      const reverse = !!edges[e.to + "-" + e.from], span = Math.abs(level[e.to] - level[e.from]);
      const bend = reverse ? 50 : span !== 1 ? Math.max(44, .3 * len) : 0;     // reverse edges bow to opposite sides
      const qx = (a.x + b.x) / 2 + nx * bend, qy = (a.y + b.y) / 2 + ny * bend;
      const [ux, uy] = unit(qx - a.x, qy - a.y), [vx, vy] = unit(qx - b.x, qy - b.y);
      const sx = a.x + ux * R, sy = a.y + uy * R, ex = b.x + vx * R, ey = b.y + vy * R;
      d = `M${sx} ${sy} Q${qx} ${qy} ${ex} ${ey}`;
      lx = .25 * sx + .5 * qx + .25 * ex + nx * 15; ly = .25 * sy + .5 * qy + .25 * ey + ny * 15;
    }
    const path = svgEl("path", { d, class: "transition", id: "t-" + pair, "marker-end": "url(#arrow)" });
    svg.appendChild(path); currentPaths[pair] = path;
    const label = svgEl("text", { x: lx, y: ly, class: "edge-label" }); label.textContent = e.syms.join(","); svg.appendChild(label);
  });

  dfa.states.forEach(s => {
    const p = pos[s], g = svgEl("g", { id: "state-" + s, class: "state" });
    g.appendChild(svgEl("circle", { cx: p.x, cy: p.y, r: R }));
    if (dfa.accepting.has(s)) g.appendChild(svgEl("circle", { cx: p.x, cy: p.y, r: R - 7, class: "inner" }));
    const t = svgEl("text", { x: p.x, y: p.y, "text-anchor": "middle" }); t.textContent = s; g.appendChild(t); svg.appendChild(g);
  });
  svg.appendChild(svgEl("circle", { id: "token", class: "token", r: 9, cx: f.x, cy: f.y }));
  setState(dfa.start);
}

/* ---------- 8. transition table ---------- */
function generateTable(dfa) {
  $("transitionHead").innerHTML = "<tr><th>State</th>" + dfa.alphabet.map(a => `<th>${a}</th>`).join("") + "</tr>";
  tableBody.innerHTML = "";
  dfa.states.forEach(s => {
    const row = document.createElement("tr"); row.dataset.state = s;
    const th = document.createElement("th"); th.scope = "row";
    th.textContent = (s === dfa.start ? "→ " : "") + s + (dfa.accepting.has(s) ? " ✓" : ""); row.appendChild(th);
    dfa.alphabet.forEach(sym => { const td = document.createElement("td"); td.dataset.input = sym; td.textContent = dfa.transitions[s][sym]; row.appendChild(td); });
    tableBody.appendChild(row);
  });
}

/* ---------- 9. animation helpers ---------- */
function renderTape(str, idx) {
  tapeEl.innerHTML = "";
  if (!str) { tapeEl.innerHTML = '<span class="hint">Your string appears here as a tape.</span>'; return; }
  [...str].forEach((ch, i) => { const c = document.createElement("div"); c.className = "cell" + (i < idx ? " done" : i === idx ? " reading" : ""); c.textContent = ch; tapeEl.appendChild(c); });
}
function setState(name, cls = "active") {
  document.querySelectorAll(".state").forEach(s => s.classList.remove("active", "accepted", "rejected"));
  $("state-" + name)?.classList.add(cls); stateEl.textContent = name;
}
function clearTable() { document.querySelectorAll("#transitionTable .active-row,#transitionTable .active-cell").forEach(e => e.classList.remove("active-row", "active-cell")); }
function highlightTable(state, sym) {
  clearTable();
  const row = document.querySelector(`#transitionTable tr[data-state="${state}"]`); if (!row) return;
  row.classList.add("active-row"); row.querySelector(`td[data-input="${sym}"]`)?.classList.add("active-cell");
}
function moveToken(path, ms, id) {
  const token = $("token"); if (!path || !token) return Promise.resolve();
  const len = path.getTotalLength(), t0 = performance.now(); token.classList.add("on");
  return new Promise(done => {
    (function frame(now) {
      if (id !== runId) { token.classList.remove("on"); return done(); }
      const p = Math.min((now - t0) / ms, 1), pt = path.getPointAtLength(p * len);
      token.setAttribute("cx", pt.x); token.setAttribute("cy", pt.y);
      if (p < 1) requestAnimationFrame(frame); else { token.classList.remove("on"); done(); }
    })(t0);
  });
}
const showError = m => { errorEl.textContent = m; errorEl.hidden = !m; };
function setBusy(b) { runBtn.disabled = inputField.disabled = b; runBtn.textContent = b ? "Running…" : "Run"; }

/* ---------- 9b. sound (Web Audio: no audio files needed) ---------- */
const Sound = (() => {
  let ctx = null;
  const on = true;                                        // sound is always enabled
  function audio() {                                      // created lazily after a user click
    if (!on) return null;
    ctx ??= new (window.AudioContext || window.webkitAudioContext)();
    if (ctx.state === "suspended") ctx.resume();
    return ctx;
  }
  function tone(freq, delay, dur, type, vol, endFreq) {
    const c = audio(); if (!c) return;
    const t = c.currentTime + delay, osc = c.createOscillator(), gain = c.createGain();
    osc.type = type; osc.frequency.setValueAtTime(freq, t);
    if (endFreq) osc.frequency.exponentialRampToValueAtTime(endFreq, t + dur);
    gain.gain.setValueAtTime(0.0001, t);                  // quick fade in/out avoids clicks
    gain.gain.exponentialRampToValueAtTime(vol, t + 0.015);
    gain.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    osc.connect(gain).connect(c.destination); osc.start(t); osc.stop(t + dur + 0.05);
  }
  /* Your own sound files: put them in the "sounds" folder next to index.html, named
     step / accepted / rejected with .mp3, .wav or .ogg. Missing files fall back to the built-in tones. */
  const clips = {};
  function loadClip(name, exts = [".mp3", ".wav", ".ogg"]) {
    if (!exts.length) return;
    const a = new Audio(); a.preload = "auto";
    a.addEventListener("canplaythrough", () => { clips[name] = a; }, { once: true });
    a.addEventListener("error", () => loadClip(name, exts.slice(1)), { once: true });   // try next format
    a.src = "sounds/" + name + exts[0];
  }
  ["step", "accepted", "rejected"].forEach(n => loadClip(n));
  function play(name, fallback) {
    if (!on) return;
    const a = clips[name];
    if (!a) return fallback();
    const copy = a.cloneNode(); copy.volume = 1;            // a copy lets quick repeats overlap
    copy.play().catch(fallback);
  }
  const STEP_FREQS = [440, 660, 550, 770, 495, 880, 590, 990];      // a different pitch per symbol
  const synthStep = sym => tone(STEP_FREQS[Math.max(0, (currentDFA?.alphabet || []).indexOf(sym)) % STEP_FREQS.length], 0, 0.13, "triangle", 0.16);
  const synthAccept = () => [523.25, 659.25, 783.99, 1046.5].forEach((f, i) => tone(f, i * 0.11, 0.3, "sine", 0.18));
  const synthReject = () => { tone(220, 0, 0.32, "sawtooth", 0.1, 130); tone(165, 0.24, 0.45, "sawtooth", 0.1, 85); };
  return {
    step: sym => play("step", () => synthStep(sym)),
    accept: () => play("accepted", synthAccept),
    reject: () => play("rejected", synthReject),
    unlock: () => audio(),
    get enabled() { return on; }
  };
})();

/* ---------- 10. generate ---------- */
function generateDFA() {
  try {
    runId++;
    const { nfa, raw, dfa } = compile(regexInput.value);
    currentDFA = dfa; regexError.hidden = true;
    drawDFA(dfa); generateTable(dfa); resetSimulation(); updateInputHint();
    messageEl.textContent = "DFA generated";
    resultEl.textContent = `DFA with ${dfa.states.length} states (NFA ${nfa.count} → subset ${raw.n} → minimized ${dfa.states.length}).`;
    setArduinoButtons();
  } catch (e) {
    if (!(e instanceof RegexError)) throw e;
    regexError.textContent = e.message; regexError.hidden = false; messageEl.textContent = "Generation failed";
  }
}

/* ---------- 11. run a string ---------- */
function updateInputHint() {
  const al = currentDFA ? currentDFA.alphabet : [];
  inputField.placeholder = al.length ? `Symbols: ${al.join(", ")}` : "Generate an FA first";
}
async function runDFA() {
  if (!currentDFA) return showError("Generate a DFA first.");
  const input = inputField.value.trim();
  if (!input) return showError("Enter a string to test.");
  const bad = [...input].find(ch => !currentDFA.alphabet.includes(ch));
  if (bad) return showError(`"${bad}" is not in this automaton's alphabet {${currentDFA.alphabet.join(", ")}}.`);
  showError("");
  const id = ++runId; setBusy(true); Sound.unlock();
  document.querySelectorAll(".transition").forEach(p => p.classList.remove("active-transition"));
  clearTable(); setState(currentDFA.start);
  resultEl.textContent = "Processing…"; resultEl.className = "result";
  let cur = currentDFA.start;
  for (let i = 0; i < input.length; i++) {
    if (id !== runId) return;
    const sym = input[i], next = currentDFA.transitions[cur][sym], path = currentPaths[cur + "-" + next];
    renderTape(input, i); highlightTable(cur, sym);
    path.classList.add("active-transition"); Sound.step(sym);
    messageEl.textContent = `Read ${sym}: ${cur} → ${next}`;
    await moveToken(path, STEP_MS, id); if (id !== runId) return;
    path.classList.remove("active-transition");
    cur = next; setState(cur); await sleep(200);
  }
  if (id !== runId) return;
  renderTape(input, input.length); clearTable();
  const ok = currentDFA.accepting.has(cur);
  setState(cur, ok ? "accepted" : "rejected");
  if (ok) Sound.accept(); else Sound.reject();
  resultEl.textContent = ok ? "✓ ACCEPTED: the string belongs to the language." : "✗ REJECTED: the string does not belong to the language.";
  resultEl.className = "result " + (ok ? "accepted" : "rejected");
  messageEl.textContent = "Stopped in " + cur; setBusy(false);
}

function resetSimulation() {
  runId++; $("token")?.classList.remove("on");
  document.querySelectorAll(".transition").forEach(p => p.classList.remove("active-transition"));
  if (currentDFA) setState(currentDFA.start); else stateEl.textContent = "-";
  clearTable(); inputField.value = ""; renderTape("", -1); messageEl.textContent = "Ready";
  resultEl.textContent = currentDFA ? "Enter a string to test this DFA." : "Generate an FA first.";
  resultEl.className = "result"; showError(""); setBusy(false);
}

/* ==========================================================
   12. ARDUINO (Web Serial). Real connection only: the status
   stays "not connected" until the browser opens a real port.
   Protocol (9600 baud, one line each):
     browser -> LOAD <n>|<alphabet>|<accepting,list>|<next states, row by row>
     Arduino -> OK                       (or ERROR:...)
     browser -> RUN <string over the alphabet>
     Arduino -> STATE:<i> per bit, then RESULT:ACCEPT | RESULT:REJECT
   Chrome/Edge on https:// or http://localhost only.
   ========================================================== */
const hw = { port: null, writer: null, reader: null, ready: false };
const connectBtn = $("connectArduinoBtn"), checkBtn = $("checkArduinoBtn");
let lineQueue = [], lineWaiter = null;

function setHw(text, cls = "") { const e = $("connectionStatus"); e.textContent = text; e.className = cls; }
function setHwResult(text, cls = "") { const e = $("arduinoResult"); e.textContent = text; e.className = cls; }
function setArduinoButtons() { checkBtn.disabled = !(hw.ready && currentDFA); }

function pushLine(l) { if (lineWaiter) { const w = lineWaiter; lineWaiter = null; w(l); } else lineQueue.push(l); }
function nextLine(ms = 4000) {
  if (lineQueue.length) return Promise.resolve(lineQueue.shift());
  return new Promise((res, rej) => {
    const t = setTimeout(() => { lineWaiter = null; rej(new Error("The Arduino did not reply in time.")); }, ms);
    lineWaiter = l => { clearTimeout(t); res(l); };
  });
}
const send = text => hw.writer.write(text + "\n");

async function readLoop() {
  let buf = "";
  try {
    for (;;) {
      const { value, done } = await hw.reader.read(); if (done) break;
      buf += value; let i;
      while ((i = buf.indexOf("\n")) >= 0) { const l = buf.slice(0, i).trim(); buf = buf.slice(i + 1); if (l) pushLine(l); }
    }
  } catch (_) { /* port closed or unplugged */ }
  hw.ready = false; hw.port = null; connectBtn.textContent = "Connect Arduino";
  setHw("Arduino not connected"); setArduinoButtons();
}

async function connectArduino() {
  if (hw.port) {                                            // toggle: disconnect
    try { await hw.reader.cancel(); await hw.writer.close(); await hw.port.close(); } catch (_) {}
    return;
  }
  if (!("serial" in navigator)) { setHw("Web Serial is not supported. Use Chrome or Edge on https:// or localhost.", "bad"); return; }
  try {
    const port = await navigator.serial.requestPort(); await port.open({ baudRate: 9600 });
    const enc = new TextEncoderStream(), dec = new TextDecoderStream();
    enc.readable.pipeTo(port.writable).catch(() => {}); port.readable.pipeTo(dec.writable).catch(() => {});
    hw.port = port; hw.writer = enc.writable.getWriter(); hw.reader = dec.readable.getReader();
    connectBtn.textContent = "Disconnect"; setHw("Port open. Waiting for the board to reset…");
    readLoop(); await sleep(2000);                          // an Uno resets when the port opens
    if (hw.port) { hw.ready = true; lineQueue = []; setHw("Arduino connected", "ok"); setArduinoButtons(); }
  } catch (e) {
    hw.port = null; setHw(e.name === "NotFoundError" ? "No port selected." : "Could not connect: " + e.message, "bad");
  }
}

async function testWithArduino() {
  const s = inputField.value.trim(), d = currentDFA;
  if (!hw.ready) return setHwResult("Connect the Arduino first.", "bad");
  if (!d) return setHwResult("Generate a DFA first.", "bad");
  if (!s || [...s].some(ch => !d.alphabet.includes(ch))) return setHwResult(`Enter a string using only {${d.alphabet.join(", ")}} to send.`, "bad");
  if (d.alphabet.length > MAX_HW_SYMBOLS) return setHwResult(`The sketch supports up to ${MAX_HW_SYMBOLS} symbols.`, "bad");
  if (d.states.length > MAX_HW_STATES) return setHwResult(`This DFA has ${d.states.length} states; the sketch supports ${MAX_HW_STATES}.`, "bad");
  const idx = n => +n.slice(1), table = [];
  d.states.forEach(st => d.alphabet.forEach(b => table.push(idx(d.transitions[st][b]))));
  setHwResult("Sending to Arduino…"); checkBtn.disabled = true; lineQueue = [];
  try {
    runDFA();                                               // animate the browser run in parallel
    await send(`LOAD ${d.states.length}|${d.alphabet.join("")}|${[...d.accepting].map(idx).join(",")}|${table.join(",")}`);
    let l = await nextLine(); if (l !== "OK") throw new Error(l);
    await send("RUN " + s);
    do { l = await nextLine(); } while (l.startsWith("STATE:"));
    if (!l.startsWith("RESULT:")) throw new Error(l);
    const hwAccept = l === "RESULT:ACCEPT", expected = simulate(d, s).accepted;
    setHwResult(`Arduino replied: ${hwAccept ? "ACCEPT" : "REJECT"}. ` + (hwAccept === expected ? "Matches the browser simulation ✓" : "MISMATCH with the browser simulation!"), hwAccept === expected ? "ok" : "bad");
  } catch (e) { setHwResult("Arduino error: " + e.message, "bad"); }
  setArduinoButtons();
}

/* ---------- 13. events ---------- */
generateBtn.addEventListener("click", generateDFA);
runBtn.addEventListener("click", runDFA);
resetBtn.addEventListener("click", () => { resetSimulation(); inputField.focus(); });
connectBtn.addEventListener("click", connectArduino);
checkBtn.addEventListener("click", testWithArduino);
inputField.addEventListener("input", () => {
  const al = currentDFA ? currentDFA.alphabet : null, typed = inputField.value.toLowerCase();
  const kept = [...typed].filter(ch => al ? al.includes(ch) : /[a-z0-9]/.test(ch)).join("");
  inputField.value = kept;
  showError(kept.length < typed.length && al ? `Only {${al.join(", ")}} are allowed.` : "");
  renderTape(kept, -1);
});
inputField.addEventListener("keydown", e => { if (e.key === "Enter" && !runBtn.disabled) runDFA(); });
regexInput.addEventListener("keydown", e => { if (e.key === "Enter") generateDFA(); });
document.querySelectorAll("[data-ex]").forEach(b => b.addEventListener("click", () => { regexInput.value = b.dataset.ex; generateDFA(); }));

/* ---------- 14. start ---------- */
renderTape("", -1); stateEl.textContent = "-"; 
regexInput.value = "(0+1)*01"; generateDFA();
setHw("Arduino not connected"); setArduinoButtons();

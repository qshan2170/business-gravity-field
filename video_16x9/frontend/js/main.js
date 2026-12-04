import { Muxer, ArrayBufferTarget } from "/vendor/mp4-muxer/build/mp4-muxer.mjs";

const W = 1920;
const H = 1080;
const FONT_SANS = '-apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif';
const FONT_SERIF = '"STIXGeneral", Georgia, "Times New Roman", serif';
const FONT_MONO = 'ui-monospace, "SF Mono", Menlo, Consolas, monospace';

const PAL = {
  bg: "#FAF8F4",
  bgDeep: "#F3EFE6",
  paper: "#FFFFFF",
  soft: "#F1F5F9",
  ink: "#131720",
  muted: "#4B5563",
  subtle: "#6B7280",
  border: "#D8DEE9",
  grid: "rgba(29, 78, 137, 0.055)",
  cobalt: "#1D4E89",
  cobaltSoft: "rgba(29, 78, 137, 0.10)",
  vermilion: "#B4432C",
  vermilionSoft: "rgba(180, 67, 44, 0.10)",
  sage: "#2E6F5E",
  sageSoft: "rgba(46, 111, 94, 0.10)",
  amber: "#92400E",
  amberSoft: "rgba(146, 64, 14, 0.10)",
  goldFill: "#D97706",
};

const TEX_KEYS = [
  "f_ode", "f_G_def", "f_G_ge1", "f_G_lt1", "f_G_eq1", "f_G_gt1", "f_Q_ceil",
  "f_coase", "f_jevons", "f_multilayer", "f_deter", "f_b_def",
  "sym_kappa", "sym_gM", "sym_delta", "sym_mueff", "sym_F0",
  "sym_oup", "sym_rho", "sym_bmid", "sym_Crep",
  "f_case_bd", "f_case_coding", "f_case_nvda", "f_case_android", "f_case_video",
  "f_eff_net", "f_eff_scale", "f_eff_matthew", "f_rat",
];

const canvas = document.getElementById("stage");
const ctx = canvas.getContext("2d", { alpha: false });
const texImgs = {};
let timeline = null;

// ---------------- Math & Easing Helpers ----------------
const clamp = (v, lo = 0, hi = 1) => Math.max(lo, Math.min(hi, v));
const lerp = (a, b, t) => a + (b - a) * clamp(t);
const easeOutCubic = (t) => 1 - Math.pow(1 - clamp(t), 3);
const easeOutBack = (t) => {
  const c1 = 1.70158;
  const c3 = c1 + 1;
  const u = clamp(t) - 1;
  return 1 + c3 * u * u * u + c1 * u * u;
};

function beatReveal(bIdx, curBeatIdx, bProg, delay = 0.0) {
  if (curBeatIdx > bIdx) return 1;
  if (curBeatIdx < bIdx) return 0;
  return easeOutCubic((bProg - delay) / 0.35);
}

// ---------------- Drawing Primitives ----------------
function drawRoundRect(x, y, w, h, r = 12, fill = null, stroke = null, lw = 1.5) {
  ctx.beginPath();
  ctx.roundRect(x, y, w, h, r);
  if (fill) {
    ctx.fillStyle = fill;
    ctx.fill();
  }
  if (stroke) {
    ctx.lineWidth = lw;
    ctx.strokeStyle = stroke;
    ctx.stroke();
  }
}

function drawText(text, x, y, {
  font = `600 24px ${FONT_SANS}`,
  color = PAL.ink,
  align = "left",
  baseline = "alphabetic",
  alpha = 1,
} = {}) {
  if (alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.font = font;
  ctx.fillStyle = color;
  ctx.textAlign = align;
  ctx.textBaseline = baseline;
  ctx.fillText(text, x, y);
  ctx.restore();
}

function wrapLines(text, maxW, font) {
  ctx.save();
  ctx.font = font;
  const words = text.split(/\s+/);
  const lines = [];
  let cur = "";
  for (const w of words) {
    const test = cur ? `${cur} ${w}` : w;
    if (ctx.measureText(test).width <= maxW) {
      cur = test;
    } else {
      if (cur) lines.push(cur);
      cur = w;
    }
  }
  if (cur) lines.push(cur);
  ctx.restore();
  return lines;
}

function drawWrappedText(text, x, y, maxW, lineH, opts = {}) {
  const lines = wrapLines(text, maxW, opts.font || `400 22px ${FONT_SANS}`);
  lines.forEach((ln, idx) => drawText(ln, x, y + idx * lineH, opts));
  return lines.length;
}

function drawTex(key, cx, cy, maxW, maxH, alpha = 1) {
  const img = texImgs[key];
  if (!img || alpha <= 0.01) return { w: 0, h: 0 };
  const scale = Math.min(maxW / img.width, maxH / img.height);
  const w = img.width * scale;
  const h = img.height * scale;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.drawImage(img, cx - w / 2, cy - h / 2, w, h);
  ctx.restore();
  return { w, h };
}

function drawArrow(x1, y1, x2, y2, color, lw = 3, head = 12, alpha = 1) {
  if (alpha <= 0.01) return;
  const ang = Math.atan2(y2 - y1, x2 - x1);
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.strokeStyle = color;
  ctx.fillStyle = color;
  ctx.lineWidth = lw;
  ctx.beginPath();
  ctx.moveTo(x1, y1);
  ctx.lineTo(x2, y2);
  ctx.stroke();
  ctx.beginPath();
  ctx.moveTo(x2, y2);
  ctx.lineTo(x2 - head * Math.cos(ang - 0.42), y2 - head * Math.sin(ang - 0.42));
  ctx.lineTo(x2 - head * Math.cos(ang + 0.42), y2 - head * Math.sin(ang + 0.42));
  ctx.closePath();
  ctx.fill();
  ctx.restore();
}

function drawCard(x, y, w, h, {
  title = "",
  badge = "",
  accent = PAL.cobalt,
  alpha = 1,
  fill = PAL.paper,
} = {}) {
  if (alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.shadowColor = "rgba(19, 23, 32, 0.06)";
  ctx.shadowBlur = 18;
  ctx.shadowOffsetY = 6;
  drawRoundRect(x, y, w, h, 14, fill, PAL.border, 1.5);
  ctx.shadowColor = "transparent";
  drawRoundRect(x, y, 6, h, [14, 0, 0, 14], accent, null);
  if (title) {
    drawText(title, x + 28, y + 38, {
      font: `700 24px ${FONT_SANS}`,
      color: PAL.ink,
    });
  }
  if (badge) {
    ctx.font = `700 14px ${FONT_MONO}`;
    const bw = ctx.measureText(badge).width + 24;
    drawRoundRect(x + w - bw - 22, y + 18, bw, 28, 6, PAL.soft, PAL.border, 1);
    drawText(badge, x + w - bw / 2 - 22, y + 37, {
      font: `700 13px ${FONT_MONO}`,
      color: accent,
      align: "center",
    });
  }
  ctx.restore();
}

// ---------------- Background & Chrome ----------------
function drawBackground(t) {
  ctx.fillStyle = PAL.bg;
  ctx.fillRect(0, 0, W, H);

  // Subtle mathematical drafting grid
  ctx.save();
  ctx.strokeStyle = PAL.grid;
  ctx.lineWidth = 1;
  const step = 48;
  for (let gx = 0; gx <= W; gx += step) {
    ctx.beginPath();
    ctx.moveTo(gx, 0);
    ctx.lineTo(gx, H);
    ctx.stroke();
  }
  for (let gy = 0; gy <= H; gy += step) {
    ctx.beginPath();
    ctx.moveTo(0, gy);
    ctx.lineTo(W, gy);
    ctx.stroke();
  }
  // Gentle radial watermark glow on right stage
  const g = ctx.createRadialGradient(1420, 480, 40, 1420, 480, 620);
  g.addColorStop(0, "rgba(29, 78, 137, 0.045)");
  g.addColorStop(1, "rgba(250, 248, 244, 0)");
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, W, H);
  ctx.restore();
}

function drawTopChrome(state, t, totalScenes, chromeAlpha = 1) {
  ctx.save();
  ctx.globalAlpha *= clamp(chromeAlpha);
  drawRoundRect(56, 20, W - 112, 54, 12, PAL.paper, PAL.border, 1.2);
  drawText("BUSINESS GRAVITY FIELD THEORY", 82, 54, {
    font: `700 17px ${FONT_MONO}`,
    color: PAL.cobalt,
  });

  // Scene pill badge center-left
  const sLabel = `${String(state.sIdx + 1).padStart(2, "0")}/${String(totalScenes).padStart(2, "0")} · ${state.scene.title.toUpperCase()}`;
  drawText(sLabel, 485, 53, {
    font: `600 16px ${FONT_SANS}`,
    color: PAL.muted,
  });

  // Lean badge + timestamp right
  drawRoundRect(W - 432, 31, 188, 32, 8, PAL.cobaltSoft, "rgba(29, 78, 137, 0.25)", 1);
  drawText("LEAN 4.36 VERIFIED", W - 338, 52, {
    font: `700 13px ${FONT_MONO}`,
    color: PAL.cobalt,
    align: "center",
  });

  const curStr = `${Math.floor(t / 60)}:${String(Math.floor(t % 60)).padStart(2, "0")}`;
  const totStr = `${Math.floor(timeline.total_duration / 60)}:${String(Math.floor(timeline.total_duration % 60)).padStart(2, "0")}`;
  drawText(`${curStr} / ${totStr}`, W - 82, 53, {
    font: `600 16px ${FONT_MONO}`,
    color: PAL.ink,
    align: "right",
  });
  ctx.restore();
}

function drawCaptions(text, alpha = 1) {
  if (!text || alpha <= 0.01) return;
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  const bx = 140;
  const by = 928;
  const bw = W - 280;
  const bh = 112;
  ctx.shadowColor = "rgba(19, 23, 32, 0.14)";
  ctx.shadowBlur = 22;
  ctx.shadowOffsetY = 6;
  drawRoundRect(bx, by, bw, bh, 16, "#131720", "#2A3447", 1.5);
  ctx.shadowColor = "transparent";

  const font = `500 29px ${FONT_SANS}`;
  const lines = wrapLines(text, bw - 96, font);
  const lineH = 38;
  const startY = by + (bh - (lines.length - 1) * lineH) / 2 + 9;
  lines.slice(0, 2).forEach((ln, idx) => {
    drawText(ln, W / 2, startY + idx * lineH, {
      font,
      color: "#F8FAFC",
      align: "center",
    });
  });
  ctx.restore();
}

function drawFooterBar(t, duration, alpha = 1) {
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  drawRoundRect(0, H - 8, W, 8, 0, PAL.border);
  const prog = clamp(t / Math.max(0.01, duration));
  drawRoundRect(0, H - 8, W * prog, 8, 0, PAL.cobalt);
  ctx.restore();
}

// ---------------- Timeline State Resolver ----------------
function getStateAt(t) {
  const scenes = timeline.scenes;
  let sIdx = scenes.length - 1;
  for (let i = 0; i < scenes.length; i++) {
    const s0 = scenes[i].start ?? scenes[i].start_time ?? 0;
    const s1 = scenes[i].end ?? scenes[i].end_time ?? 0;
    if (t >= s0 && t < s1) {
      sIdx = i;
      break;
    }
  }
  const scene = scenes[sIdx];
  const sceneStart = scene.start ?? scene.start_time ?? 0;
  const sceneEnd = scene.end ?? scene.end_time ?? 0;
  const sElapsed = Math.max(0, t - sceneStart);
  const sProg = clamp(sElapsed / Math.max(0.01, scene.duration));

  const beats = (scene.beat_timings || []).map((bt) => ({
    start: bt.start,
    end: bt.end,
    speechEnd: bt.speech_end ?? bt.end,
    text: bt.text,
    clauses: bt.clauses || [{ text: bt.text, start: bt.start, end: bt.end }],
  }));

  let bIdx = Math.max(0, beats.length - 1);
  for (let i = 0; i < beats.length; i++) {
    if (t >= beats[i].start && t < beats[i].end) {
      bIdx = i;
      break;
    }
  }
  const b = beats[bIdx] || { start: sceneStart, end: sceneEnd, speechEnd: sceneEnd, text: "", clauses: [] };
  const bProg = clamp((t - b.start) / Math.max(0.01, b.end - b.start));

  let activeClause = b.clauses[0] || { text: b.text };
  for (const cl of b.clauses) {
    if (t >= cl.start - 0.04 && t <= cl.end + 0.08) {
      activeClause = cl;
      break;
    }
  }

  return {
    sIdx,
    scene,
    sElapsed,
    sProg,
    bIdx,
    bProg,
    beatCount: beats.length,
    speechEnd: b.speechEnd,
    activeClauseText: activeClause ? activeClause.text : b.text,
  };
}

// ============================================================
// SCENE RENDERERS (Part I + Part II Only — 100% English)
// ============================================================

// Scene 1: The Compounding Paradox
function renderScene01(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);

  // Header Question Banner
  drawCard(64, 96, 1792, 168, {
    title: "The Empirical Puzzle Across Software & Industrial Markets",
    badge: "SECTION 1 · MOTIVATION",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawText("Why do deep technical fortresses plateau linearly while ecosystems compound supercritically?", 92, 190, {
    font: `600 32px ${FONT_SERIF}`,
    color: PAL.cobalt,
    alpha: b0,
  });
  drawText("High standalone engineering quality (F0) + high gross margin (>85%) can still hit a finite ceiling Q* = F0 / mu_eff.", 92, 234, {
    font: `400 22px ${FONT_SANS}`,
    color: PAL.muted,
    alpha: b0,
  });

  // Left: Trajectory Chart Comparison
  drawCard(64, 290, 880, 610, {
    title: "Finite Technical Fortress vs. Supercritical Compounding",
    badge: "METZLER PHASE SPLIT",
    accent: PAL.vermilion,
    alpha: b0,
  });
  const ox = 148, oy = 815, pw = 740, ph = 390;
  drawArrow(ox, oy, ox + pw, oy, PAL.muted, 2.5, 10, b0);
  drawArrow(ox, oy, ox, oy - ph, PAL.muted, 2.5, 10, b0);
  drawText("Time t / Adoption Cohorts", ox + pw - 20, oy + 36, { font: `600 18px ${FONT_SANS}`, color: PAL.muted, align: "right", alpha: b0 });
  drawText("Active Flow Q(t)", ox + 14, oy - ph + 16, { font: `600 18px ${FONT_SANS}`, color: PAL.muted, alpha: b0 });

  // Exponential supercritical curve (G > 1)
  ctx.save();
  ctx.globalAlpha = clamp(b0);
  const traceP = easeOutCubic(clamp((st.sElapsed) / 2.2));
  ctx.beginPath();
  for (let i = 0; i <= 60; i++) {
    const u = (i / 60) * traceP;
    const px = ox + u * (pw - 40);
    const py = oy - 35 - 310 * Math.pow(u, 2.2);
    if (i === 0) ctx.moveTo(px, py);
    else ctx.lineTo(px, py);
  }
  ctx.strokeStyle = PAL.sage;
  ctx.lineWidth = 5;
  ctx.stroke();

  // Bounded linear fortress ceiling (G < 1)
  ctx.beginPath();
  for (let i = 0; i <= 60; i++) {
    const u = (i / 60) * traceP;
    const px = ox + u * (pw - 40);
    const py = oy - 35 - 155 * (1 - Math.exp(-4.2 * u));
    if (i === 0) ctx.moveTo(px, py);
    else ctx.lineTo(px, py);
  }
  ctx.strokeStyle = PAL.vermilion;
  ctx.lineWidth = 4.5;
  ctx.stroke();
  // Asymptote dashed line
  ctx.setLineDash([8, 6]);
  ctx.beginPath();
  ctx.moveTo(ox, oy - 190);
  ctx.lineTo(ox + pw - 35, oy - 190);
  ctx.strokeStyle = "rgba(180, 67, 44, 0.55)";
  ctx.lineWidth = 2;
  ctx.stroke();
  ctx.setLineDash([]);
  ctx.restore();

  drawText("G > 1 · Self-Reinforcing Flywheel", ox + pw - 24, oy - 344, { font: `700 19px ${FONT_SANS}`, color: PAL.sage, align: "right", alpha: b0 });
  drawText("G < 1 · Ceiling Q* = F0 / mu_eff", ox + pw - 24, oy - 208, { font: `700 19px ${FONT_SANS}`, color: PAL.vermilion, align: "right", alpha: b0 });

  // Right Top: Theorem Claim (Beat 1)
  drawCard(972, 290, 884, 290, {
    title: "Formally Proved Theorem (Lean 4.36.0)",
    badge: "PROPOSITION 3.5",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_Q_ceil", 1185, 425, 290, 115, b1);
  drawWrappedText(
    "Whenever cross-customer sedimentation (kappa) or feedback (g_M) vanishes, increasing F_0 only lifts a linear steady state—never a phase transition.",
    1365, 385, 455, 34, { font: `500 22px ${FONT_SANS}`, color: PAL.ink, alpha: b1 }
  );

  // Right Bottom: Two Pillars Preview (Beat 2)
  drawCard(972, 608, 884, 292, {
    title: "Two Governing Pillars",
    badge: "SYNTHESIS",
    accent: PAL.cobalt,
    alpha: b2,
  });
  drawRoundRect(1002, 684, 396, 184, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1.2);
  drawText("1. Spectral Gravity Number", 1024, 722, { font: `700 21px ${FONT_SANS}`, color: PAL.cobalt, alpha: b2 });
  drawTex("f_G_def", 1200, 798, 250, 100, b2);

  drawRoundRect(1426, 684, 402, 184, 10, PAL.amberSoft, "rgba(146,64,14,0.25)", 1.2);
  drawText("2. Supply-Chain Deterrence", 1448, 722, { font: `700 21px ${FONT_SANS}`, color: PAL.amber, alpha: b2 });
  drawTex("f_b_def", 1626, 798, 310, 85, b2);
}

// Scene 2: Axiom I - Gravity Number & All 5 Symbols
function renderScene02(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);
  const b5 = beatReveal(5, st.bIdx, st.bProg);

  // Left: ODE + Gravity Number Definition
  drawCard(64, 96, 860, 420, {
    title: "Coupled Planar Metzler ODE System",
    badge: "EQ. (8)-(9)",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_ode", 494, 198, 790, 90, b0);
  drawText("M(t): Deposited ecosystem mass (shared libraries, digital twins, installed devices)", 96, 286, {
    font: `500 20px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });
  drawText("Q(t): Active transaction / consumption flow across customers", 96, 322, {
    font: `500 20px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });

  // Big Gravity Number Box (Beat 1)
  drawRoundRect(92, 355, 804, 136, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawTex("f_G_def", 232, 423, 240, 114, b1);
  drawText("Dimensionless Reproduction Ratio", 390, 408, { font: `700 22px ${FONT_SANS}`, color: PAL.cobalt, alpha: b1 });
  drawText("Threshold: G >= 1  (rho(K) = sqrt(G))", 390, 446, { font: `600 17px ${FONT_MONO}`, color: PAL.muted, alpha: b1 });

  // Left Bottom: 4 Symbol Cards (Beats 2 & 3)
  drawCard(64, 540, 860, 360, {
    title: "Exact Meaning of Every Parameter",
    badge: "SYMBOL DECODER",
    accent: PAL.sage,
    alpha: Math.max(b2, b3),
  });
  const syms = [
    { img: "sym_kappa", name: "Sedimentation Rate", desc: "Cross-customer asset retention per transaction", col: PAL.cobalt, rev: b2, x: 92, y: 616 },
    { img: "sym_gM", name: "Mass Feedback", desc: "How deposited mass M pulls in new demand Q", col: PAL.sage, rev: b2, x: 500, y: 616 },
    { img: "sym_delta", name: "Mass Decay", desc: "Depreciating knowledge & obsolete compatibility", col: PAL.vermilion, rev: b3, x: 92, y: 752 },
    { img: "sym_mueff", name: "Delivery Friction", desc: "Customer churn + marginal fulfillment drag", col: PAL.amber, rev: b3, x: 500, y: 752 },
  ];
  for (const s of syms) {
    ctx.save();
    ctx.globalAlpha *= clamp(s.rev);
    drawRoundRect(s.x, s.y, 386, 118, 10, PAL.soft, PAL.border, 1.2);
    drawTex(s.img, s.x + 50, s.y + 58, 72, 62, 1);
    drawText(s.name, s.x + 104, s.y + 44, { font: `700 20px ${FONT_SANS}`, color: s.col });
    drawWrappedText(s.desc, s.x + 104, s.y + 74, 268, 22, { font: `400 16px ${FONT_SANS}`, color: PAL.muted });
    ctx.restore();
  }

  // Right Side: Phase Bifurcation & Finite Ceiling vs Runaway (Beats 4 & 5)
  drawCard(952, 96, 904, 804, {
    title: "Transcritical Bifurcation at G = 1",
    badge: "THM. 3.3 - THM. 3.6",
    accent: st.bIdx >= 5 ? PAL.sage : PAL.vermilion,
    alpha: b0,
  });

  // Top sub-card: Finite ceiling (Beat 4)
  drawRoundRect(984, 174, 840, 220, 12, PAL.vermilionSoft, PAL.vermilion, 1.8 * clamp(b4));
  drawText("Subcritical Regime (G < 1  or  kappa * g_M = 0)", 1012, 214, { font: `700 23px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4 });
  drawTex("sym_F0", 1040, 290, 72, 70, b4);
  drawText("Even extreme quality F_0 converges globally to", 1110, 282, { font: `500 21px ${FONT_SANS}`, color: PAL.ink, alpha: b4 });
  drawTex("f_Q_ceil", 1680, 294, 220, 110, b4);
  drawText("Growth stops once inflow matches damping mu_eff.", 1110, 326, { font: `400 19px ${FONT_SANS}`, color: PAL.muted, alpha: b4 });

  // Bottom sub-card: Phase Diagram + Critical Threshold (Beat 5)
  drawRoundRect(984, 420, 840, 448, 12, PAL.sageSoft, PAL.sage, 1.8 * clamp(b5));
  drawText("Supercritical Phase Transition (G >= 1  =>  dL/dt >= delta * F_0 > 0)", 1012, 460, { font: `700 22px ${FONT_SANS}`, color: PAL.sage, alpha: b5 });
  drawTex("f_G_ge1", 1168, 562, 290, 112, b5);
  drawText("Transcritical Threshold:", 1352, 524, { font: `700 21px ${FONT_SANS}`, color: PAL.ink, alpha: b5 });
  drawWrappedText("Numerator (kappa * g_M) beats Denominator (delta * mu_eff).", 1352, 558, 446, 26, { font: `400 18px ${FONT_SANS}`, color: PAL.muted, alpha: b5 });
  drawText("No finite equilibrium exists without congestion!", 1352, 622, { font: `600 18px ${FONT_SANS}`, color: PAL.sage, alpha: b5 });

  // Bifurcation gauge bar
  const gx = 1030, gy = 716, gw = 740;
  drawRoundRect(gx, gy, gw * 0.48, 42, [8, 0, 0, 8], "rgba(180,67,44,0.22)", PAL.vermilion, 1.5);
  drawRoundRect(gx + gw * 0.48, gy, gw * 0.52, 42, [0, 8, 8, 0], "rgba(46,111,94,0.24)", PAL.sage, 1.5);
  drawText("G < 1 : Subcritical Plateau", gx + gw * 0.24, gy + 27, { font: `700 17px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b5 });
  drawText("G >= 1 : Supercritical Field", gx + gw * 0.74, gy + 27, { font: `700 17px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b5 });
  const pinX = gx + gw * (0.48 + 0.34 * easeOutBack(b5));
  ctx.save();
  ctx.globalAlpha = clamp(b5);
  ctx.fillStyle = PAL.ink;
  ctx.beginPath();
  ctx.moveTo(pinX, gy - 4);
  ctx.lineTo(pinX - 8, gy - 18);
  ctx.lineTo(pinX + 8, gy - 18);
  ctx.closePath();
  ctx.fill();
  ctx.restore();
  drawTex("f_G_eq1", gx + gw * 0.48, gy + 92, 120, 52, b5);
}

// Scene 3: Axiom II - Coase, Jevons, Deterrence & Nash Bargaining
function renderScene03(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // Top-Left Card: Coase Boundary (Beat 0)
  drawCard(64, 96, 876, 360, {
    title: "1. Asymmetric Coase Boundary",
    badge: "PROP. 3.3 & THM. 3.4",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_coase", 215, 214, 240, 72, b0);
  drawWrappedText("Inside friction (Phi_in) stays below outside cost (Phi_out). Symmetric zero friction triggers defection for any dp > 0.", 360, 194, 540, 26, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, alpha: b0,
  });
  drawRoundRect(94, 286, 816, 134, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1);
  drawText("Retention Gap = Phi_out - Phi_in", 122, 332, { font: `700 22px ${FONT_MONO}`, color: PAL.cobalt, alpha: b0 });
  drawText("Ecosystem workflow friction inside the platform stays strictly lower than migrating outside.", 122, 372, { font: `400 19px ${FONT_SANS}`, color: PAL.ink, alpha: b0 });

  // Bottom-Left Card: Dual-Layer Jevons + Multilayer Outbid (Beat 1)
  drawCard(64, 480, 876, 420, {
    title: "2. Gross-Profit Jevons & Multi-Layer Outbidding",
    badge: "THM. 3.2 & PROP. 3.7",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_jevons", 335, 610, 440, 105, b1);
  drawWrappedText("Falling price (dp < 0) destroys profit unless marginal unit cost falls faster (dc < 0).", 575, 586, 330, 28, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b1,
  });
  drawRoundRect(94, 718, 816, 150, 10, PAL.amberSoft, PAL.amber, 1.2 * clamp(b1));
  drawTex("f_multilayer", 252, 792, 290, 70, b1);
  drawWrappedText("Indirect cross-layer surplus R_extra > 0 outbids single-layer rivals while expanding gross profit.", 420, 774, 466, 26, {
    font: `600 18px ${FONT_SANS}`, color: PAL.amber, alpha: b1,
  });

  // Top-Right Card: Forward-Integration Deterrence (Beat 2)
  drawCard(972, 96, 884, 360, {
    title: "3. Forward-Integration Deterrence Inequality",
    badge: "PROP. 3.8",
    accent: PAL.ink,
    alpha: b2,
  });
  drawTex("f_deter", 1414, 210, 760, 72, b2);
  const cols = [
    { k: "C_rep", l: "Replication Cost", c: PAL.vermilion, x: 1004 },
    { k: "C_switch", l: "Migration Penalty", c: PAL.cobalt, x: 1290 },
    { k: "L_order", l: "Wholesale Order Loss", c: PAL.sage, x: 1576 },
  ];
  cols.forEach((it) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b2);
    drawRoundRect(it.x, 280, 252, 138, 10, PAL.soft, it.c, 1.5);
    drawText(it.k, it.x + 126, 326, { font: `700 24px ${FONT_MONO}`, color: it.c, align: "center" });
    drawText(it.l, it.x + 126, 368, { font: `500 18px ${FONT_SANS}`, color: PAL.ink, align: "center" });
    drawText("Downstream Shield", it.x + 126, 396, { font: `400 15px ${FONT_SANS}`, color: PAL.muted, align: "center" });
    ctx.restore();
  });

  // Bottom-Right Card: Nash Bargaining Theorem (Beats 3 & 4)
  drawCard(972, 480, 884, 420, {
    title: "4. Asymmetric Nash Bargaining Middleware Share",
    badge: "THM. 3.9 & COR. 3.3",
    accent: st.bIdx >= 4 ? PAL.vermilion : PAL.cobalt,
    alpha: Math.max(b3, b4),
  });
  drawTex("f_b_def", 1414, 598, 520, 96, b3);
  drawText("o_up : Supplier bypass efficiency (0 to 1)  |  rho : Inter-supplier substitutability", 1414, 672, {
    font: `600 15px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b3,
  });

  // Collapse warning bar (Beat 4)
  drawRoundRect(1004, 712, 820, 156, 12, PAL.vermilionSoft, PAL.vermilion, 1.8 * clamp(b4));
  drawText("CRITICAL COROLLARY 3.3(i): STATELESS ROUTER COLLAPSE", 1032, 756, {
    font: `700 20px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
  });
  drawText("If bypass o_up = 1 (zero proprietary state lock-in), then EVEN WITH rho = 1", 1032, 798, {
    font: `600 20px ${FONT_SANS}`, color: PAL.ink, alpha: b4,
  });
  drawText("(infinite supplier competition), middleware rent b_mid* = 0 identically.", 1032, 834, {
    font: `700 21px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
  });
}

// Scene 4: Cases 1 & 2 - ByteDance vs AI Coding Squeeze
function renderScene04(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  // Left Half: Case 1 - ByteDance Multi-Layer Outbidding (Beat 0)
  drawCard(64, 96, 868, 804, {
    title: "Case 1: Multi-Layer Cash-Flow Funnel",
    badge: "PROP. 3.7 · SUPERCRITICAL",
    accent: PAL.amber,
    alpha: b0,
  });
  drawText("ByteDance / Douyin Ecosystem", 96, 180, { font: `700 30px ${FONT_SERIF}`, color: PAL.amber, alpha: b0 });

  // Vertical Stack Architecture
  const layers = [
    { t: "Layer 3 · Indirect Surplus (R_extra > 0)", s: "In-app Live Commerce, Local Services & Brand Ads", y: 230, c: PAL.sage },
    { t: "Layer 2 · Shared Attention & Graph Mass M(t)", s: "Cross-session taste profile & creator network", y: 368, c: PAL.cobalt },
    { t: "Layer 1 · User Acquisition Subsidy", s: "Free content consumption outbids pure-SaaS CAC", y: 506, c: PAL.amber },
  ];
  layers.forEach((ly) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b0);
    drawRoundRect(102, ly.y, 792, 108, 12, PAL.soft, ly.c, 2);
    drawText(ly.t, 128, ly.y + 42, { font: `700 22px ${FONT_SANS}`, color: ly.c });
    drawText(ly.s, 128, ly.y + 80, { font: `400 19px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawArrow(498, 342, 498, 364, PAL.cobalt, 3, 10, b0);
  drawArrow(498, 480, 498, 502, PAL.amber, 3, 10, b0);

  drawRoundRect(102, 654, 792, 208, 12, PAL.amberSoft, PAL.amber, 1.5 * clamp(b0));
  drawTex("f_case_bd", 498, 728, 720, 70, b0);
  drawText("Single-layer tools cannot match multi-layer LTV bid ceiling r_v + R_extra.", 498, 818, {
    font: `600 20px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b0,
  });

  // Right Half: Case 2 - AI Coding Wrapper Margin Squeeze (Beats 1, 2, 3)
  drawCard(968, 96, 888, 804, {
    title: "Case 2: AI Coding Wrappers vs. Model Labs",
    badge: "COR. 3.3(i) · MARGIN SQUEEZE",
    accent: PAL.vermilion,
    alpha: b1,
  });
  drawText("Upstream Model Labs Ship Native Agents", 1000, 180, { font: `700 30px ${FONT_SERIF}`, color: PAL.vermilion, alpha: b1 });

  // Flow diagram showing upstream squeeze
  drawRoundRect(1012, 232, 340, 118, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawText("Upstream Model Labs", 1182, 278, { font: `700 22px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1 });
  drawText("Weights + Native CLI/IDE Agents", 1182, 314, { font: `400 17px ${FONT_SANS}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(1468, 232, 344, 118, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b1));
  drawText("Thin Coding Wrappers", 1640, 278, { font: `700 22px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawText("C_rep -> 0 (Weeks to replicate)", 1640, 314, { font: `600 17px ${FONT_MONO}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawArrow(1356, 291, 1464, 291, PAL.vermilion, 3.5, 11, b1);

  // Beat 2: Local Code Repos -> o_up -> 1
  drawRoundRect(1012, 386, 800, 194, 12, PAL.soft, PAL.border, 1.5 * clamp(b2));
  drawText("Why Bypass Efficiency o_up Collapses Toward 1:", 1040, 428, { font: `700 22px ${FONT_SANS}`, color: PAL.ink, alpha: b2 });
  drawWrappedText(
    "Source repositories live locally on developer machines (Git, standard files) rather than inside a proprietary cloud state graph. Migration cost C_switch approaches zero.",
    1040, 468, 744, 30, { font: `400 20px ${FONT_SANS}`, color: PAL.muted, alpha: b2 }
  );

  // Beat 3: Multi-model routing -> b_mid* -> 0
  drawRoundRect(1012, 608, 800, 254, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b3));
  drawTex("f_case_coding", 1412, 686, 680, 76, b3);
  drawText("Multi-model routing (rho -> 1) yields ZERO margin protection when o_up -> 1.", 1412, 774, {
    font: `700 21px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b3,
  });
  drawText("User subscription dollars pass straight upstream to API token inference costs.", 1412, 816, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b3,
  });
}

// Scene 5: Cases 3 & 4 - NVIDIA, Apple/Android Deterrence Flip & World Models
function renderScene05(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // 3 Clean Panoramic Vertical Columns across 1920px!
  // Col 1: NVIDIA CUDA + Jevons (Beats 0 & 1)
  drawCard(64, 96, 576, 804, {
    title: "Case 3: Compute Stack Fortress",
    badge: "FY16-FY25 10-K",
    accent: PAL.sage,
    alpha: b0,
  });
  drawText("NVIDIA + CUDA Ecosystem", 92, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.sage, alpha: b0 });
  drawWrappedText("Twenty years of CUDA kernels & tooling build huge Coase gap Phi_out >> Phi_in.", 92, 224, 520, 30, {
    font: `400 20px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });

  // Mini accelerating sparkline (Beat 1)
  drawRoundRect(92, 314, 520, 260, 12, PAL.soft, PAL.border, 1.2 * clamp(b1));
  const bars = [3.0, 4.1, 5.7, 7.2, 6.8, 10.4, 17.5, 15.4, 44.3, 97.9]; // GP in $B FY16-FY25
  bars.forEach((val, idx) => {
    const bx = 114 + idx * 48;
    const bh = clamp(b1) * (val / 98) * 185;
    drawRoundRect(bx, 540 - bh, 34, bh, [4, 4, 0, 0], idx >= 7 ? PAL.sage : PAL.cobalt);
  });
  drawText("Audited Gross Profit: $3.03B -> $97.86B", 352, 352, { font: `700 20px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b1 });
  drawText("32.31x Multiplier | 47.1% CAGR | R2_exp = 0.970", 352, 562, { font: `600 15px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(92, 608, 520, 250, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b1));
  drawTex("f_case_nvda", 352, 692, 470, 74, b1);
  drawWrappedText("Falling $/FLOP + ecosystem mass drives convex margin expansion (60.5% -> 75.0%).", 114, 780, 476, 28, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b1,
  });

  // Col 2: Apple/Android Deterrence Flip (Beats 2 & 3)
  drawCard(672, 96, 576, 804, {
    title: "Case 4a: Deterrence Flip Shock",
    badge: "GARTNER 2009-13",
    accent: PAL.cobalt,
    alpha: b2,
  });
  drawText("Apple Active Base vs. Android", 700, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.cobalt, alpha: b2 });
  drawWrappedText("Apple anchors downstream services on 2.35B active devices (o_up << 1). Earlier, closed OS stacks insulated incumbents with massive C_rep.", 700, 224, 520, 28, {
    font: `400 19px ${FONT_SANS}`, color: PAL.muted, alpha: b2,
  });

  // Android share surge chart (Beat 3)
  drawRoundRect(700, 344, 520, 240, 12, PAL.soft, PAL.border, 1.2 * clamp(b3));
  const andShares = [
    { y: "2009", v: 3.9 }, { y: "2010", v: 22.7 }, { y: "Q4'11", v: 50.9 }, { y: "Q4'12", v: 69.7 }, { y: "2013", v: 78.4 },
  ];
  andShares.forEach((pt, idx) => {
    const px = 755 + idx * 96;
    const h = clamp(b3) * (pt.v / 85) * 145;
    drawRoundRect(px - 22, 540 - h, 44, h, [6, 6, 0, 0], idx >= 2 ? PAL.cobalt : PAL.muted);
    drawText(`${pt.v}%`, px, 532 - h, { font: `700 15px ${FONT_MONO}`, color: PAL.ink, align: "center", alpha: b3 });
    drawText(pt.y, px, 566, { font: `600 14px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b3 });
  });
  drawText("Android Global OS Share Shock (dC < 0)", 960, 376, { font: `700 19px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b3 });

  drawRoundRect(700, 608, 520, 250, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b3));
  drawTex("f_case_android", 960, 692, 470, 74, b3);
  drawWrappedText("Open-source Android collapsed C_rep, flipping Prop. 3.9 and letting Samsung take #1 handset share.", 722, 774, 476, 28, {
    font: `500 19px ${FONT_SANS}`, color: PAL.ink, alpha: b3,
  });

  // Col 3: AI Video & World Model Endgame (Beat 4)
  drawCard(1280, 96, 576, 804, {
    title: "Case 4b: Video & World Models",
    badge: "SEC. 6 ARCHETYPES",
    accent: PAL.amber,
    alpha: b4,
  });
  drawText("Three Surviving Supercritical Hubs", 1308, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.amber, alpha: b4 });
  const hubs = [
    { h: "I. Compute & Physics Runtimes", d: "Deterministic solvers & CUDA kernels (Phi_out >> Phi_in)", c: PAL.cobalt, y: 232 },
    { h: "II. Stateful Scene & Compliance Hubs", d: "Persistent 3D graphs & enterprise audit state (o_up << 1)", c: PAL.sage, y: 374 },
    { h: "III. Multi-Layer Consumer Funnels", d: "Indirect ad & marketplace LTV (R_extra > 0)", c: PAL.amber, y: 516 },
  ];
  hubs.forEach((hb) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(1308, hb.y, 520, 118, 12, PAL.soft, hb.c, 1.8);
    drawText(hb.h, 1330, hb.y + 44, { font: `700 21px ${FONT_SANS}`, color: hb.c });
    drawWrappedText(hb.d, 1330, hb.y + 76, 476, 26, { font: `400 18px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawRoundRect(1308, 668, 520, 190, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b4));
  drawTex("f_case_video", 1568, 738, 475, 68, b4);
  drawText("Models commoditize when downstream owns state!", 1568, 822, {
    font: `700 20px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b4,
  });
}

// Scene 6: Unification of Network, Scale & Matthew Effects
function renderScene06(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  // Top Central Anchor Formula Banner (Beat 0)
  drawCard(64, 96, 1792, 166, {
    title: "Exact Algebraic Unification Under One Spectral Threshold",
    badge: "SECTION 3.4 · TABLE 1",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_G_def", 320, 206, 260, 100, b0);
  drawWrappedText(
    "Network externalities, economies of scale, and Matthew-effect divergence are not separate qualitative heuristics—they act on distinct parameter terms inside G.",
    520, 178, 1280, 32, { font: `500 23px ${FONT_SERIF}`, color: PAL.ink, alpha: b0 }
  );

  // 3 Unification Cards Side-by-Side (Beats 1, 2, 3)
  const cards = [
    {
      title: "1. Network Effects",
      sub: "Numerator Pathway (kappa * g_M)",
      tex: "f_eff_net",
      thm: "Cor. 3.2 · network_effect_insufficient_when_subcritical",
      body: "Cross-user connections boost kappa * g_M, yet trajectories remain capped at a finite steady state whenever churn (mu_eff) keeps G < 1. Also applies to non-social model weights & priors.",
      col: PAL.cobalt,
      bg: PAL.cobaltSoft,
      rev: b1,
      x: 64,
    },
    {
      title: "2. Economies of Scale",
      sub: "Denominator Compression (mu_eff down, c_dot < 0)",
      tex: "f_eff_scale",
      thm: "Prop. 3.6 · scale_effect_raises_ceiling_but_cannot_phase_transition",
      body: "Cutting marginal delivery friction strictly raises static ceiling F_0 / mu_eff linearly. Yet without sedimentation or feedback (kappa * g_M = 0), G = 0 identically—never igniting takeoff alone.",
      col: PAL.amber,
      bg: PAL.amberSoft,
      rev: b2,
      x: 672,
    },
    {
      title: "3. Share Concentration (T2)",
      sub: "Anti-Matthew Dilution vs. Cross-Rivalry",
      tex: "f_eff_matthew",
      thm: "Thm. T2 · share_dynamics_uncoupled_vs_coupled",
      body: "Positive baseline inflow b dilutes leader share under uncoupled growth. Relative concentration requires coupled rivalry: (beta - gamma) * x1 * x2 > b.",
      col: PAL.sage,
      bg: PAL.sageSoft,
      rev: b3,
      x: 1280,
    },
  ];

  cards.forEach((cd) => {
    drawCard(cd.x, 290, 576, 610, {
      title: cd.title,
      badge: cd.sub.split(" ")[0].toUpperCase(),
      accent: cd.col,
      alpha: cd.rev,
    });
    drawText(cd.sub, cd.x + 28, 374, { font: `700 20px ${FONT_SANS}`, color: cd.col, alpha: cd.rev });
    drawRoundRect(cd.x + 28, 408, 520, 146, 12, cd.bg, cd.col, 1.5 * clamp(cd.rev));
    drawTex(cd.tex, cd.x + 288, 481, 480, 96, cd.rev);
    drawWrappedText(cd.body, cd.x + 28, 596, 520, 32, { font: `400 20px ${FONT_SANS}`, color: PAL.ink, alpha: cd.rev });
    drawRoundRect(cd.x + 28, 814, 520, 56, 8, PAL.soft, PAL.border, 1);
    drawText(cd.thm, cd.x + 288, 848, { font: `700 11px ${FONT_MONO}`, color: cd.col, align: "center", alpha: cd.rev });
  });
}

// Scene 7: Mechanized Lean 4 Proof & Empirical SEC Verdict (ending hold)
function renderScene07(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  const isEndingHold = st.bIdx === st.beatCount - 1 && t > st.speechEnd;
  const chromeFade = isEndingHold ? clamp(1 - (t - st.speechEnd) / 0.35) : 1;

  // Left: Lean 4 Kernel Audit Card (Beats 0 & 1)
  drawCard(64, 96, 868, 540, {
    title: "Mechanized Verification in Lean 4.36.0",
    badge: "ZERO SORRY · ZERO MATHLIB",
    accent: PAL.cobalt,
    alpha: b0,
  });
  const stats = [
    { val: "59", lbl: "Audited Lean 4 Theorems", col: PAL.cobalt },
    { val: "0", lbl: "Parametric Choice / sorry", col: PAL.sage },
    { val: "T5", lbl: "Excludes Oscillatory Games", col: PAL.amber },
    { val: "Rat", lbl: "BGFOrderedField Consistency", col: PAL.sage },
  ];
  stats.forEach((s, idx) => {
    const col = idx % 2;
    const row = Math.floor(idx / 2);
    const sx = 96 + col * 412;
    const sy = 178 + row * 124;
    const rev = idx < 2 ? b0 : b1;
    ctx.save();
    ctx.globalAlpha *= clamp(rev);
    drawRoundRect(sx, sy, 392, 104, 12, PAL.soft, PAL.border, 1.4);
    drawText(s.val, sx + 22, sy + 56, { font: `700 36px ${FONT_MONO}`, color: s.col });
    drawText(s.lbl, sx + 106, sy + 52, { font: `600 16.5px ${FONT_SANS}`, color: PAL.ink });
    drawText("C1-C5 & T1-T5 audited", sx + 106, sy + 78, { font: `500 13px ${FONT_MONO}`, color: PAL.muted });
    ctx.restore();
  });
  drawRoundRect(96, 444, 804, 158, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b1));
  drawTex("f_rat", 498, 502, 660, 62, b1);
  drawText("Zero Classical.choice across parametric proofs; T5 bounds away oscillatory games.", 498, 574, {
    font: `600 17.5px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1,
  });

  // Right: Empirical SEC 12-Firm + Segment Validation Summary (Beat 2)
  drawCard(968, 96, 888, 540, {
    title: "12-Firm SEC EDGAR + Fieller & Andrews Tests",
    badge: "210 ANN · 690 QTR",
    accent: PAL.sage,
    alpha: b2,
  });
  const rows = [
    { e: "NVDA / MSFT / TSM", reg: "Exp (phi > 1)", mult: "68% / 24%", fit: "Nonstationary Guard (G > 1)", c: PAL.sage },
    { e: "AWS / Apple Svcs", reg: "Segment Flywheel", mult: "5.0x / 3.1x", fit: "Audited 10-K/Q R-Schedules", c: PAL.sage },
    { e: "Dropbox (DBX)", reg: "Congested Stat.", mult: "$2.79B/yr", fit: "Fieller 95% [$2.49B, $3.52B]", c: PAL.cobalt },
    { e: "Chegg / Intel", reg: "Andrews (p=0.029)", mult: "27.0 / 24.9", fit: "CHGG 2024Q3 · INTC 2022Q3", c: PAL.vermilion },
    { e: "Perm Test (I vs II)", reg: "C(10,3)=120", mult: "+15.3 pp", fit: "4Y CAGR MW 2-sided p=0.033", c: PAL.amber },
  ];
  rows.forEach((r, idx) => {
    const ry = 186 + idx * 84;
    ctx.save();
    ctx.globalAlpha *= clamp(b2);
    drawRoundRect(1000, ry, 824, 68, 10, PAL.soft, r.c, 1.4);
    drawText(r.e, 1020, ry + 41, { font: `700 18px ${FONT_SANS}`, color: PAL.ink });
    drawText(r.reg, 1218, ry + 41, { font: `600 15.5px ${FONT_SANS}`, color: r.c });
    drawText(r.mult, 1485, ry + 41, { font: `700 18.5px ${FONT_MONO}`, color: r.c, align: "center" });
    drawText(r.fit, 1806, ry + 41, { font: `500 14.2px ${FONT_MONO}`, color: PAL.muted, align: "right" });
    ctx.restore();
  });

  // Bottom Full-Width Ending Card (Beat 3 + Hold)
  drawCard(64, 664, 1792, 236, {
    title: "Strategic Conclusion: Two Necessary Conditions for Durable Moats",
    badge: "VERIFIED VERDICT",
    accent: PAL.sage,
    alpha: b3,
  });
  drawRoundRect(96, 744, 836, 124, 12, PAL.sageSoft, PAL.sage, 1.8 * clamp(b3));
  drawText("1. Clear G = (kappa * g_M) / (delta * mu_eff) >= 1", 124, 792, { font: `700 24px ${FONT_SANS}`, color: PAL.sage, alpha: b3 });
  drawText("Sediment cross-customer assets faster than churn & obsolescence decay.", 124, 834, { font: `400 20px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

  drawRoundRect(988, 744, 836, 124, 12, PAL.cobaltSoft, PAL.cobalt, 1.8 * clamp(b3));
  drawText("2. Anchor Persistent State Lock-In (o_up << 1)", 1016, 792, { font: `700 24px ${FONT_SANS}`, color: PAL.cobalt, alpha: b3 });
  drawText("Ensure b_mid* = (1 - o_up) * rho > 0 so upstream models remain interchangeable.", 1016, 834, { font: `400 20px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

  return { chromeFade };
}

// ---------------- Frame Orchestrator ----------------
function drawFrame(t) {
  if (!timeline) return;
  const st = getStateAt(t);
  drawBackground(t);

  const isFinalBeat = st.sIdx === timeline.scenes.length - 1 && st.bIdx === st.beatCount - 1;
  let res = { chromeFade: 1 };
  switch (st.sIdx) {
    case 0: renderScene01(t, st); break;
    case 1: renderScene02(t, st); break;
    case 2: renderScene03(t, st); break;
    case 3: renderScene04(t, st); break;
    case 4: renderScene05(t, st); break;
    case 5: renderScene06(t, st); break;
    default: res = renderScene07(t, st) || { chromeFade: 1 }; break;
  }

  const chromeAlpha = isFinalBeat ? (res.chromeFade ?? 1) : 1;
  drawTopChrome(st, t, timeline.scenes.length, chromeAlpha);

  const subFade = !isFinalBeat || t <= st.speechEnd ? 1 : clamp(1 - (t - st.speechEnd) / 0.28);
  if (st.activeClauseText && subFade > 0.02) {
    drawCaptions(st.activeClauseText, subFade);
  }
  drawFooterBar(t, timeline.total_duration, chromeAlpha);
}

// ---------------- Resource Loader & WebCodecs Encoder ----------------
function loadImage(url) {
  return new Promise((resolve, reject) => {
    const img = new Image();
    img.onload = () => resolve(img);
    img.onerror = () => reject(new Error(`Failed to load ${url}`));
    img.src = url;
  });
}

async function initResources() {
  const resp = await fetch("./timeline.json");
  timeline = await resp.json();
  await Promise.all(
    TEX_KEYS.map(async (k) => {
      texImgs[k] = await loadImage(`./assets/tex/${k}.png`);
    })
  );
}

function resolveMuxerCodec(codec) {
  if (codec.startsWith("hvc") || codec.startsWith("hev")) return "hevc";
  if (codec.startsWith("vp09") || codec.startsWith("vp9")) return "vp9";
  if (codec.startsWith("vp8")) return "vp8";
  if (codec.startsWith("av01")) return "av1";
  return "avc";
}

async function encodeAll({
  duration,
  fps = 30,
  codec = "avc1.640028",
  width = W,
  height = H,
  bitrate = 8000000,
  hardware = true,
  startFrame = 0,
  endFrame = null,
} = {}) {
  if (typeof VideoEncoder === "undefined") {
    throw new Error("WebCodecs VideoEncoder is not available");
  }
  const startWall = performance.now();
  const totalFrames = Math.ceil(duration * fps);
  const stopFrame = endFrame != null ? Math.min(totalFrames, endFrame) : totalFrames;
  const frameDurationUs = Math.round(1_000_000 / fps);
  const hwModes = hardware
    ? ["prefer-hardware", "no-preference", "prefer-software"]
    : ["no-preference", "prefer-software"];
  const candidates = [codec, "avc1.640028", "avc1.4d002a", "avc1.4d0028", "avc1.42001f", "vp09.00.10.08"];
  const codecList = [...new Set(candidates.filter(Boolean))];

  let chosenCodec = null;
  let chosenHw = null;
  for (const cand of codecList) {
    for (const mode of hwModes) {
      const cfg = {
        codec: cand, width, height, bitrate, framerate: fps,
        hardwareAcceleration: mode, latencyMode: "quality",
      };
      if (cand.startsWith("avc1")) cfg.avc = { format: "avc" };
      try {
        const sup = await VideoEncoder.isConfigSupported(cfg);
        if (sup && sup.supported) {
          chosenCodec = cand;
          chosenHw = mode;
          break;
        }
      } catch {
        /* try next */
      }
    }
    if (chosenCodec) break;
  }
  if (!chosenCodec || !chosenHw) {
    throw new Error(`No supported WebCodecs config for ${width}x${height}@${fps}`);
  }

  const muxerCodec = resolveMuxerCodec(chosenCodec);
  const muxer = new Muxer({
    target: new ArrayBufferTarget(),
    video: { codec: muxerCodec, width, height, frameRate: fps },
    fastStart: "in-memory",
    firstTimestampBehavior: "strict",
  });

  let encodeError = null;
  const encoder = new VideoEncoder({
    output: (chunk, meta) => muxer.addVideoChunk(chunk, meta),
    error: (err) => {
      encodeError = err instanceof Error ? err : new Error(String(err));
    },
  });

  const encCfg = {
    codec: chosenCodec, width, height, bitrate, framerate: fps,
    hardwareAcceleration: chosenHw, latencyMode: "quality",
  };
  if (chosenCodec.startsWith("avc1")) encCfg.avc = { format: "avc" };
  encoder.configure(encCfg);

  const gopFrames = Math.max(1, fps * 2);
  let encodedCount = 0;

  for (let f = startFrame; f < stopFrame; f++) {
    if (encodeError) throw encodeError;
    const t = Math.min(duration - 0.001, f / fps);
    drawFrame(t);
    const vf = new VideoFrame(canvas, {
      timestamp: encodedCount * frameDurationUs,
      duration: frameDurationUs,
    });
    encoder.encode(vf, { keyFrame: encodedCount === 0 || encodedCount % gopFrames === 0 });
    vf.close();
    encodedCount++;
    if (encoder.encodeQueueSize > 24) {
      await encoder.flush();
    }
  }

  if (encodeError) throw encodeError;
  await encoder.flush();
  if (encodeError) throw encodeError;
  encoder.close();
  muxer.finalize();

  return {
    buffer: muxer.target.buffer,
    encodeSeconds: (performance.now() - startWall) / 1000,
    frames: encodedCount,
    codec: chosenCodec,
    hardwareAcceleration: chosenHw,
  };
}

await initResources();
drawFrame(0);

window.__render = {
  duration: timeline.total_duration,
  getDuration: () => timeline.total_duration,
  getMeta: () => ({ width: W, height: H, title: timeline.title }),
  seek: (t) => drawFrame(t),
  renderFrame: (t) => drawFrame(t),
  encodeAll,
};

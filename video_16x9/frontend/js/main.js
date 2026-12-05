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
  "f_hjb", "f_lerner", "f_skiba", "f_G_def", "f_G_ge1", "f_Q_ceil", "f_thm3_mini",
  "f_coase", "f_resolvent", "f_kamke", "f_deter", "f_b_def",
  "sym_kappa", "sym_gM", "sym_delta", "sym_eta", "sym_F0",
  "f_case_bd", "f_case_coding", "f_case_nvda", "f_case_android", "f_case_video",
  "f_thm3_dichot", "f_eff_net", "f_eff_scale", "f_eff_matthew", "f_rat",
  "f_wp_bd", "f_wp_cursor", "f_wp_nvda", "f_wp_apple", "f_wp_video",
];

const canvas = document.getElementById("stage");
const ctx = canvas.getContext("2d", { alpha: false });
const texImgs = {};
const inlineTexImgs = {};
let inlineTexMeta = {};
const tintedInlineCache = new Map();
const MATH_SCALE = 1.12;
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

function tokenizeRich(str) {
  const s = String(str ?? "");
  const out = [];
  const re = /\{tex:([A-Za-z0-9_]+)\}/g;
  let last = 0;
  let m;
  while ((m = re.exec(s)) !== null) {
    if (m.index > last) out.push({ type: "text", text: s.slice(last, m.index) });
    out.push({ type: "tex", key: m[1] });
    last = re.lastIndex;
  }
  if (last < s.length) out.push({ type: "text", text: s.slice(last) });
  return out;
}

function parseFontPx(font) {
  const m = String(font || "").match(/(\d+(?:\.\d+)?)px\b/);
  return m ? parseFloat(m[1]) : 22;
}

function getInlineMetrics(key, fontSize) {
  const meta = inlineTexMeta[key];
  const img = inlineTexImgs[key];
  if (!meta || !img) {
    return { w: fontSize * 0.8, h: fontSize, ascent: fontSize * 0.8, descent: fontSize * 0.2, padX: 1.5 };
  }
  const scale = (fontSize * MATH_SCALE) / meta.em;
  return {
    w: meta.w * scale,
    h: meta.h * scale,
    ascent: meta.ascent * scale,
    descent: meta.descent * scale,
    padX: Math.max(1.2, fontSize * 0.045),
  };
}

function getTintedInlineTex(key, color) {
  const img = inlineTexImgs[key];
  if (!img) return null;
  const cacheKey = `${key}|${color}`;
  if (tintedInlineCache.has(cacheKey)) return tintedInlineCache.get(cacheKey);
  const c = document.createElement("canvas");
  c.width = img.width;
  c.height = img.height;
  const octx = c.getContext("2d");
  octx.drawImage(img, 0, 0);
  octx.globalCompositeOperation = "source-in";
  octx.fillStyle = color;
  octx.fillRect(0, 0, c.width, c.height);
  tintedInlineCache.set(cacheKey, c);
  return c;
}

function measureRichWidth(text, font) {
  const fontSize = parseFontPx(font);
  const tokens = tokenizeRich(text);
  ctx.save();
  ctx.font = font;
  let w = 0;
  for (const tok of tokens) {
    if (tok.type === "text") {
      w += ctx.measureText(tok.text).width;
    } else {
      const im = getInlineMetrics(tok.key, fontSize);
      w += im.w + im.padX * 2;
    }
  }
  ctx.restore();
  return w;
}

const CAPTION_TEX_RULES = [
  [/\bone plus sqrt one minus g1 times one minus g2\b/g, "{tex:ign_rhs}"],
  [/\bsqrt g1 g2\b/g, "{tex:sqrt_g1g2}"],
  [/\bmax g1,\s*g2\b/g, "{tex:max_g1g2}"],
  [/\bkappa psi\b/g, "{tex:kpsi}"],
  [/\bone over alpha\b/g, "{tex:inva}"],
  [/\br plus eta\b/g, "{tex:r_plus_eta}"],
  [/\bF zero\b/g, "{tex:F0}"],
  [/p=0\.005/g, "{tex:p_0005}"],
  [/\bG0_eff\b/g, "{tex:G0eff}"],
  [/\bG_sec\b/g, "{tex:Gsec}"],
  [/\bo_up\b/g, "{tex:oup}"],
  [/\bM_S\b/g, "{tex:MS}"],
  [/\btheta-haircut\b/g, "{tex:theta}-haircut"],
  [/\btheta\b/g, "{tex:theta}"],
  [/\b(?:eta)\b/g, "{tex:eta}"],
  [/\bg1\b/g, "{tex:g1}"],
  [/\bstock M\b/g, "stock {tex:M}"],
  [/\bdemand Q\b/g, "demand {tex:Q}"],
  [/\bpricing p\b/g, "pricing {tex:p}"],
  [/\bcost c\b/g, "cost {tex:c}"],
  [/\brate r\b/g, "rate {tex:r}"],
  [/\bspillover s\b/g, "spillover {tex:s}"],
  [/\bcoupling s\b/g, "coupling {tex:s}"],
];

function formatCaptionForCanvas(text) {
  let out = String(text || "");
  for (const [pat, rep] of CAPTION_TEX_RULES) {
    out = out.replace(pat, rep);
  }
  return out;
}

function drawText(text, x, y, {
  font = `600 24px ${FONT_SANS}`,
  color = PAL.ink,
  align = "left",
  baseline = "alphabetic",
  alpha = 1,
} = {}) {
  if (alpha <= 0.01) return;
  const s = String(text ?? "");
  ctx.save();
  ctx.globalAlpha *= clamp(alpha);
  ctx.font = font;
  ctx.fillStyle = color;

  if (!s.includes("{tex:")) {
    ctx.textAlign = align;
    ctx.textBaseline = baseline;
    ctx.fillText(s, x, y);
    ctx.restore();
    return;
  }

  const fontSize = parseFontPx(font);
  const tokens = tokenizeRich(s);
  const totalW = measureRichWidth(s, font);
  let curX = x;
  if (align === "center") curX = x - totalW / 2;
  else if (align === "right") curX = x - totalW;

  ctx.textBaseline = "alphabetic";
  let yBase = y;
  if (baseline === "middle") {
    const tm = ctx.measureText("M");
    yBase = y + (tm.actualBoundingBoxAscent - tm.actualBoundingBoxDescent) / 2;
  }

  ctx.textAlign = "left";
  for (const tok of tokens) {
    if (tok.type === "text") {
      if (tok.text) {
        ctx.fillText(tok.text, curX, yBase);
        curX += ctx.measureText(tok.text).width;
      }
    } else {
      const im = getInlineMetrics(tok.key, fontSize);
      const tinted = getTintedInlineTex(tok.key, color);
      if (tinted) {
        ctx.drawImage(tinted, curX + im.padX, yBase - im.ascent, im.w, im.h);
      }
      curX += im.w + im.padX * 2;
    }
  }
  ctx.restore();
}

function wrapLines(text, maxW, font) {
  const words = String(text || "").split(/\s+/).filter(Boolean);
  const lines = [];
  let cur = "";
  for (const w of words) {
    const test = cur ? `${cur} ${w}` : w;
    if (measureRichWidth(test, font) <= maxW) {
      cur = test;
    } else {
      if (cur) lines.push(cur);
      cur = w;
    }
  }
  if (cur) lines.push(cur);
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
  const richCaption = formatCaptionForCanvas(text);
  const lines = wrapLines(richCaption, bw - 96, font);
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
    badge: "V5 · LEMMA 1 & THM. 1–3",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawText("Why do deep technical fortresses plateau linearly while ecosystems compound supercritically?", 92, 190, {
    font: `600 32px ${FONT_SERIF}`,
    color: PAL.cobalt,
    alpha: b0,
  });
  drawText("Without feedback ({tex:kg_eq0}), quality {tex:F0} hits ceiling {tex:F0_div_mu0}; partial retention {tex:theta} lowers Skiba mass {tex:MS_et}.", 92, 234, {
    font: `400 21.5px ${FONT_SANS}`,
    color: PAL.muted,
    alpha: b0,
  });

  // Left: Quantitative V5 HJB Bistable Policy p*(M) Plot (from hjb_skiba_results.json)
  drawCard(64, 290, 880, 610, {
    title: "Bistable HJB Policy {tex:pstar_M} Across Skiba Threshold {tex:MS}",
    badge: "THM. 1 · HJB SOLVER",
    accent: PAL.vermilion,
    alpha: b0,
  });
  const ox = 148, oy = 815, pw = 740, ph = 390;
  const mx = (mVal) => ox + (mVal / 4.0) * (pw - 30);
  const py = (pVal) => oy - 24 - (pVal / 3.4) * (ph - 44);
  // Below-cost penetration zone
  ctx.save();
  ctx.globalAlpha *= clamp(b0);
  const yCost = py(1.45);
  ctx.fillStyle = "rgba(46, 111, 94, 0.08)";
  ctx.fillRect(ox, yCost, pw - 30, oy - 24 - yCost);
  ctx.setLineDash([7, 5]);
  ctx.beginPath();
  ctx.moveTo(ox, yCost);
  ctx.lineTo(ox + pw - 20, yCost);
  ctx.strokeStyle = "rgba(180, 67, 44, 0.6)";
  ctx.lineWidth = 2;
  ctx.stroke();
  ctx.setLineDash([]);
  drawText("{tex:c_145} (Cost Floor)", ox + pw - 24, yCost - 10, { font: `600 15px ${FONT_SANS}`, color: PAL.vermilion, align: "right" });

  drawArrow(ox, oy, ox + pw, oy, PAL.muted, 2.5, 10, 1);
  drawArrow(ox, oy, ox, oy - ph, PAL.muted, 2.5, 10, 1);
  drawText("Installed Base {tex:M}", ox + pw - 16, oy + 36, { font: `600 18px ${FONT_SANS}`, color: PAL.muted, align: "right" });
  drawText("Price {tex:pstar_M}", ox + 14, oy - ph + 16, { font: `600 18px ${FONT_SANS}`, color: PAL.muted });

  const traceFrac = easeOutCubic(clamp((st.sElapsed) / 2.0));
  const drawBranch = (pts, col, lw) => {
    ctx.beginPath();
    pts.forEach(([mVal, pVal], idx) => {
      const px = mx(mVal), yv = py(pVal);
      if (idx === 0) ctx.moveTo(px, yv);
      else ctx.lineTo(px, yv);
    });
    ctx.strokeStyle = col;
    ctx.lineWidth = lw;
    ctx.stroke();
  };
  ctx.save();
  ctx.beginPath();
  ctx.rect(ox - 4, oy - ph - 10, (pw - 20) * traceFrac + 8, ph + 30);
  ctx.clip();
  // theta=0.0 baseline (M_S = 0.917)
  drawBranch([[0,3.10],[0.26,2.95],[0.52,2.75],[0.78,2.50],[0.91,2.34]], PAL.vermilion, 4.2);
  drawBranch([[1.04,1.33],[1.30,1.51],[1.82,1.88],[2.60,2.29],[3.90,2.65]], PAL.vermilion, 4.2);
  ctx.setLineDash([5, 5]);
  ctx.beginPath(); ctx.moveTo(mx(0.917), oy); ctx.lineTo(mx(0.917), oy - ph + 30); ctx.strokeStyle = PAL.vermilion; ctx.lineWidth = 2; ctx.stroke();
  // theta=0.5 partial retention (M_S = 0.373)
  ctx.setLineDash([]);
  drawBranch([[0,3.10],[0.13,3.03],[0.26,2.94]], PAL.sage, 4.5);
  drawBranch([[0.39,0.00],[0.65,0.00],[1.04,0.00],[1.17,0.21],[1.43,0.62],[1.95,1.21],[2.60,1.68],[3.90,2.20]], PAL.sage, 4.5);
  ctx.setLineDash([5, 5]);
  ctx.beginPath(); ctx.moveTo(mx(0.373), oy); ctx.lineTo(mx(0.373), oy - ph + 30); ctx.strokeStyle = PAL.sage; ctx.lineWidth = 2; ctx.stroke();
  ctx.setLineDash([]);
  ctx.restore();

  const supPillText = "{tex:theta_05} · {tex:MS_0373} ({tex:pstar_0} zone)";
  const supPillFont = `700 17px ${FONT_SANS}`;
  const supPillW = measureRichWidth(supPillText, supPillFont) + 28;
  drawRoundRect(mx(1.12), py(0.65) - 20, supPillW, 38, 10, "rgba(255, 255, 255, 0.94)", PAL.sage, 1.5);
  drawText(supPillText, mx(1.12) + supPillW / 2, py(0.65) + 6, { font: supPillFont, color: PAL.sage, align: "center" });

  const subPillText = "{tex:theta_0} · {tex:MS_0917} ({tex:eta_024})";
  const subPillFont = `700 17px ${FONT_SANS}`;
  const subPillW = measureRichWidth(subPillText, subPillFont) + 28;
  drawRoundRect(mx(1.55), py(2.85) - 20, subPillW, 38, 10, "rgba(255, 255, 255, 0.94)", PAL.vermilion, 1.5);
  drawText(subPillText, mx(1.55) + subPillW / 2, py(2.85) + 6, { font: subPillFont, color: PAL.vermilion, align: "center" });
  ctx.restore();

  // Right Top: HJB + Skiba Theorem Claim (Beat 1)
  drawCard(972, 290, 884, 290, {
    title: "Theorem 1 & Theorem 3 Synthesis",
    badge: "HJB · SKIBA · SPILLOVERS",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_skiba", 1414, 412, 740, 74, b1);
  drawWrappedText(
    "Below critical mass {tex:MS_et}, shocks collapse incumbents; splitting budget dilutes growth unless spillover {tex:s} beats {tex:max_g1g2}.",
    1014, 488, 796, 32, { font: `500 20px ${FONT_SANS}`, color: PAL.ink, alpha: b1 }
  );

  // Right Bottom: Two Quantitative Pillars Preview (Beat 2)
  drawCard(972, 608, 884, 292, {
    title: "Verified V5 Mathematical Core",
    badge: "177 DECLS · 87 AUDITED",
    accent: PAL.cobalt,
    alpha: b2,
  });
  ctx.save();
  ctx.globalAlpha *= clamp(b2);
  // Mini plot 1: Skiba Cushioning M_S(eta, theta)
  drawRoundRect(1002, 684, 412, 184, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1.2);
  drawText("1. Skiba Cushion {tex:MS_et}", 1020, 718, { font: `700 18.5px ${FONT_SANS}`, color: PAL.cobalt });
  drawArrow(1030, 846, 1388, 846, PAL.muted, 1.6, 7, 1);
  drawArrow(1030, 846, 1030, 738, PAL.muted, 1.6, 7, 1);
  const miniTh0 = [[0.06,0.14],[0.12,0.42],[0.20,0.79],[0.28,1.03],[0.35,1.20]];
  const miniTh5 = [[0.16,0.12],[0.24,0.37],[0.28,0.70],[0.35,1.01]];
  [[miniTh0, PAL.vermilion], [miniTh5, PAL.sage]].forEach(([pts, col]) => {
    ctx.beginPath();
    pts.forEach(([ev, mv], k) => {
      const px = 1030 + (ev / 0.37) * 345, yv = 844 - (mv / 1.3) * 94;
      k === 0 ? ctx.moveTo(px, yv) : ctx.lineTo(px, yv);
    });
    ctx.strokeStyle = col; ctx.lineWidth = 3; ctx.stroke();
  });
  drawText("{tex:theta_0}", 1205, 762, { font: `700 14px ${FONT_SANS}`, color: PAL.vermilion });
  drawText("{tex:theta_05}", 1280, 818, { font: `700 14px ${FONT_SANS}`, color: PAL.sage });

  // Mini plot 2: Two-Layer rho(theta1) Dichotomy
  drawRoundRect(1434, 684, 394, 184, 10, PAL.amberSoft, "rgba(146,64,14,0.25)", 1.2);
  drawText("2. Spillover Threshold {tex:rho_t1}", 1452, 718, { font: `700 18.5px ${FONT_SANS}`, color: PAL.amber });
  drawArrow(1464, 846, 1802, 846, PAL.muted, 1.6, 7, 1);
  drawArrow(1464, 846, 1464, 738, PAL.muted, 1.6, 7, 1);
  [[0.40, PAL.vermilion], [0.95, PAL.sage]].forEach(([sv, col]) => {
    ctx.beginPath();
    for (let i = 0; i <= 30; i++) {
      const th1 = i / 30;
      const g1 = 0.70, g2 = 0.45, a = 1 - th1;
      const trace = g1 * th1 + g2 * a;
      const det = g1 * g2 * th1 * a - sv * sv * th1 * a;
      const rv = 0.5 * (trace + Math.sqrt(Math.max(0, trace * trace - 4 * det)));
      const px = 1464 + th1 * 324, yv = 844 - ((rv - 0.35) / 0.55) * 94;
      i === 0 ? ctx.moveTo(px, yv) : ctx.lineTo(px, yv);
    }
    ctx.strokeStyle = col; ctx.lineWidth = 3; ctx.stroke();
  });
  drawText("{tex:s_gt_g1} : Split", 1625, 756, { font: `700 14px ${FONT_SANS}`, color: PAL.sage, align: "center" });
  drawText("{tex:t1star_eq1}", 1742, 822, { font: `700 14px ${FONT_SANS}`, color: PAL.vermilion });
  ctx.restore();
}

// Scene 2: Lemma 1 & Theorem 1 - Dynamic HJB, Penetration Pricing & Skiba Threshold
function renderScene02(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // Left Top: Nonlocal HJB + Lerner-Jevons (Beats 0 & 1)
  drawCard(64, 96, 860, 420, {
    title: "Nonlocal HJB Control & Dynamic Penetration Pricing",
    badge: "LEMMA 1 & THM. 1",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_hjb", 494, 198, 790, 84, b0);
  drawText("{tex:Mt}: Installed base with Poisson shocks {tex:et_pair}; {tex:Q_exp_def}", 96, 282, {
    font: `500 18.5px ${FONT_SANS}`, color: PAL.muted, alpha: b0,
  });

  drawRoundRect(92, 336, 804, 152, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawTex("f_lerner", 494, 394, 720, 68, b1);
  drawText("Lemma 1 (Lean verified): Optimal penetration {tex:pstar_lt_c} whenever {tex:kpsi_gt_inva}", 494, 464, {
    font: `600 17.5px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1,
  });

  // Left Bottom: 4 Core Parameters (Beats 2 & 3)
  drawCard(64, 540, 860, 360, {
    title: "Hill S-Shape, Hazard {tex:eta} & Retention {tex:theta}",
    badge: "PARAMETER DECODER",
    accent: PAL.sage,
    alpha: Math.max(b0, b2),
  });
  const syms = [
    { img: "sym_kappa", name: "Deposition Rate", desc: "Installed-base stickiness per customer flow {tex:Q}", col: PAL.cobalt, rev: b0, x: 92, y: 616 },
    { img: "sym_gM", name: "Hill Saturation", desc: "S-shaped response peaking at secant {tex:M_eq_KM}", col: PAL.sage, rev: b0, x: 500, y: 616 },
    { img: "sym_delta", name: "Decay Rate {tex:delta}", desc: "Baseline moat depreciation rate", col: PAL.vermilion, rev: b2, x: 92, y: 752 },
    { img: "sym_eta", name: "Hazard & Retention", desc: "Shock arrival {tex:eta} and surviving fraction {tex:theta}", col: PAL.amber, rev: b3, x: 500, y: 752 },
  ];
  for (const s of syms) {
    ctx.save();
    ctx.globalAlpha *= clamp(s.rev);
    drawRoundRect(s.x, s.y, 386, 118, 10, PAL.soft, PAL.border, 1.2);
    drawTex(s.img, s.x + 50, s.y + 58, 76, 62, 1);
    drawText(s.name, s.x + 104, s.y + 44, { font: `700 20px ${FONT_SANS}`, color: s.col });
    drawWrappedText(s.desc, s.x + 104, s.y + 74, 268, 22, { font: `400 16px ${FONT_SANS}`, color: PAL.muted });
    ctx.restore();
  }

  // Right Side: Skiba Critical Mass & Partial Retention (Beats 2, 3, 4)
  drawCard(952, 96, 904, 804, {
    title: "Skiba Threshold {tex:MS_et} & Secant Gravity",
    badge: "THM. 1 · UPWIND HJB",
    accent: st.bIdx >= 3 ? PAL.sage : PAL.vermilion,
    alpha: b2,
  });

  // Top sub-card: Quantitative M_S(eta, theta) cushioning plot + Theorem 1(c) (Beats 2 & 3)
  ctx.save();
  ctx.globalAlpha *= clamp(b2);
  drawRoundRect(984, 174, 840, 268, 12, PAL.sageSoft, PAL.sage, 1.8);
  drawText("Skiba Cushioning {tex:MS_et} Under Poisson Shock {tex:eta}", 1012, 208, { font: `700 20px ${FONT_SANS}`, color: PAL.sage });
  // Real HJB sweep plot on left (x: 1020..1420, y: 230..412)
  const sx0 = 1028, sy0 = 408, spw = 385, sph = 162;
  const sx = (e) => sx0 + (e / 0.36) * spw;
  const sy = (m) => sy0 - (m / 1.28) * sph;
  drawArrow(sx0, sy0, sx0 + spw + 12, sy0, PAL.muted, 1.8, 7, 1);
  drawArrow(sx0, sy0, sx0, sy0 - sph - 10, PAL.muted, 1.8, 7, 1);
  const sweepData = [
    { pts: [[0.06,0.142],[0.08,0.235],[0.10,0.324],[0.12,0.424],[0.16,0.625],[0.20,0.786],[0.24,0.917],[0.28,1.029],[0.35,1.204]], col: PAL.vermilion, lbl: "{tex:theta_0}", lx: 0.11, ly: 0.78 },
    { pts: [[0.10,0.096],[0.12,0.193],[0.16,0.436],[0.20,0.707],[0.24,0.866],[0.28,0.981],[0.35,1.147]], col: PAL.amber, lbl: null },
    { pts: [[0.16,0.123],[0.20,0.221],[0.24,0.373],[0.28,0.696],[0.35,1.010]], col: PAL.sage, lbl: "{tex:theta_05}", lx: 0.255, ly: 0.36 },
    { pts: [[0.28,0.146],[0.35,0.217]], col: PAL.cobalt, lbl: "{tex:theta_07}", lx: 0.29, ly: 0.27 },
  ];
  sweepData.forEach(({ pts, col, lbl, lx, ly }) => {
    ctx.beginPath();
    pts.forEach(([e, m], idx) => (idx === 0 ? ctx.moveTo(sx(e), sy(m)) : ctx.lineTo(sx(e), sy(m))));
    ctx.strokeStyle = col; ctx.lineWidth = 3.2; ctx.stroke();
    if (lbl) drawText(lbl, sx(lx), sy(ly), { font: `700 13.5px ${FONT_SANS}`, color: col });
  });
  // Highlight eta=0.24 drop (0.917 -> 0.373) when b3 activates
  if (b3 > 0.05) {
    ctx.save();
    ctx.globalAlpha *= clamp(b3);
    drawArrow(sx(0.24), sy(0.917) + 4, sx(0.24), sy(0.373) - 4, PAL.ink, 2.2, 7, 1);
    ctx.fillStyle = PAL.vermilion; ctx.beginPath(); ctx.arc(sx(0.24), sy(0.917), 5, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = PAL.sage; ctx.beginPath(); ctx.arc(sx(0.24), sy(0.373), 5, 0, Math.PI * 2); ctx.fill();
    ctx.restore();
  }
  drawText("Hazard {tex:eta}", sx0 + spw, sy0 + 22, { font: `600 14px ${FONT_SANS}`, color: PAL.muted, align: "right" });

  // Formula + text on right (x: 1450..1808)
  drawTex("f_skiba", 1630, 260, 355, 58, 1);
  drawWrappedText(
    "For {tex:theta_eq_0}, {tex:r} maps to {tex:r_plus_eta}. For {tex:theta_gt_0} (Richardson {tex:p_ord}), at {tex:eta_024} retention cuts {tex:MS_0917} to {tex:MS_0373}.",
    1448, 316, 360, 25, { font: `400 16.5px ${FONT_SANS}`, color: PAL.ink, alpha: Math.max(b2, b3) }
  );
  ctx.restore();

  // Bottom sub-card: Secant Criticality G_sec >= 1 vs F_0 cap (Beat 4)
  if (b4 > 0.01) {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(984, 464, 840, 404, 12, PAL.amberSoft, PAL.amber, 1.8);
    drawText("Hill Origin Flattening Requires Global Secant Criticality {tex:Gsec_ge1}", 1012, 504, { font: `700 21px ${FONT_SANS}`, color: PAL.amber });
    drawTex("f_G_ge1", 1185, 616, 310, 110, 1);
    drawWrappedText("Standalone quality {tex:F0} without feedback ({tex:kg_eq0}) hits linear cap {tex:F0_div_mu0}.", 1385, 566, 415, 28, { font: `500 19px ${FONT_SANS}`, color: PAL.ink });
    drawWrappedText("Crossing {tex:Gsec_ge1} above Skiba mass {tex:MS} unlocks upper steady-state takeoff.", 1385, 636, 415, 28, { font: `600 19px ${FONT_SANS}`, color: PAL.sage });

    const gx = 1030, gy = 766, gw = 740;
    drawRoundRect(gx, gy, gw * 0.45, 40, [8, 0, 0, 8], "rgba(180,67,44,0.22)", PAL.vermilion, 1.5);
    drawRoundRect(gx + gw * 0.45, gy, gw * 0.55, 40, [0, 8, 8, 0], "rgba(46,111,94,0.24)", PAL.sage, 1.5);
    drawText("{tex:M_lt_MS} : Low Trap Basin", gx + gw * 0.225, gy + 26, { font: `700 16.5px ${FONT_SANS}`, color: PAL.vermilion, align: "center" });
    drawText("{tex:M_gt_MS} : Below-Cost Subsidy → Flywheel", gx + gw * 0.725, gy + 26, { font: `700 16.5px ${FONT_SANS}`, color: PAL.sage, align: "center" });
    ctx.restore();
  }
}

// Scene 3: Theorem 2 Theta-Resolvent, Coase, Kamke & Deterrence
function renderScene03(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);
  const b4 = beatReveal(4, st.bIdx, st.bProg);

  // Top-Left Card: Coase Boundary (Beat 0)
  drawCard(64, 96, 876, 360, {
    title: "1. Asymmetric Coase Friction Gap",
    badge: "AXIOM A3",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_coase", 215, 214, 240, 72, b0);
  drawWrappedText("Inside coordination friction ({tex:Phi_in}) stays strictly below outside migration cost ({tex:Phi_out}). Zero friction breaks retention on any {tex:dp_gt0}.", 360, 194, 540, 26, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, alpha: b0,
  });
  drawRoundRect(94, 286, 816, 134, 10, PAL.cobaltSoft, "rgba(29,78,137,0.25)", 1);
  drawText("Retention Tolerance: {tex:dp_le_dPhi}", 122, 332, { font: `700 22px ${FONT_SANS}`, color: PAL.cobalt, alpha: b0 });
  drawText("Endogenous state lock-in keeps switching costs higher outside the platform.", 122, 372, { font: `400 19px ${FONT_SANS}`, color: PAL.ink, alpha: b0 });

  // Bottom-Left Card: Theorem 2 Resolvent & Kamke Envelope (Beats 1, 2, 3)
  drawCard(64, 480, 876, 420, {
    title: "2. Theorem 2: {tex:Theta}-Resolvent & Kamke Bound",
    badge: "LEAN SEC. 12",
    accent: PAL.sage,
    alpha: b1,
  });
  drawTex("f_resolvent", 502, 588, 800, 72, b1);
  drawWrappedText("Moat-only destruction ({tex:thetaM0_Q1}) keeps higher effective risk than exit, yet high {tex:eta} reverses {tex:G0eff} below 1.", 98, 646, 800, 26, {
    font: `500 17.5px ${FONT_SANS}`, color: PAL.ink, alpha: Math.max(b1, b2),
  });
  drawRoundRect(94, 720, 816, 150, 10, PAL.amberSoft, PAL.amber, 1.3 * clamp(b3));
  drawTex("f_kamke", 502, 780, 770, 72, b3);
  drawText("Kamke comparison bounds congested HJB PV globally above by linear secant majorant.", 502, 844, {
    font: `600 17px ${FONT_SANS}`, color: PAL.amber, align: "center", alpha: b3,
  });

  // Top-Right Card: Forward-Integration Deterrence (Beat 4)
  drawCard(972, 96, 884, 360, {
    title: "3. Forward-Integration Deterrence Inequality",
    badge: "PROP. T4",
    accent: PAL.ink,
    alpha: b4,
  });
  drawTex("f_deter", 1414, 210, 760, 72, b4);
  const cols = [
    { k: "{tex:Crep}", l: "Replication Cost", c: PAL.vermilion, x: 1004 },
    { k: "{tex:Cswitch}", l: "Migration Penalty", c: PAL.cobalt, x: 1290 },
    { k: "{tex:Lorder}", l: "Wholesale Order Loss", c: PAL.sage, x: 1576 },
  ];
  cols.forEach((it) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(it.x, 280, 252, 138, 10, PAL.soft, it.c, 1.5);
    drawText(it.k, it.x + 126, 326, { font: `700 26px ${FONT_SANS}`, color: it.c, align: "center" });
    drawText(it.l, it.x + 126, 368, { font: `500 18px ${FONT_SANS}`, color: PAL.ink, align: "center" });
    drawText("Downstream Shield", it.x + 126, 396, { font: `400 15px ${FONT_SANS}`, color: PAL.muted, align: "center" });
    ctx.restore();
  });

  // Bottom-Right Card: BRW Bargaining Share (Beat 4)
  drawCard(972, 480, 884, 420, {
    title: "4. Asymmetric BRW Bargaining Share",
    badge: "T4 & C5 · COLLAPSE COR.",
    accent: PAL.cobalt,
    alpha: b4,
  });
  drawTex("f_b_def", 1414, 598, 620, 88, b4);
  drawText("{tex:oup}: Upstream bypass  |  {tex:omid}: Midstream option  |  {tex:rho}: Supplier substitutability", 1414, 672, {
    font: `600 15.5px ${FONT_SANS}`, color: PAL.muted, align: "center", alpha: b4,
  });

  drawRoundRect(1004, 712, 820, 156, 12, PAL.vermilionSoft, PAL.vermilion, 1.8 * clamp(b4));
  drawText("STATELESS ROUTER COLLAPSE COROLLARY", 1032, 756, {
    font: `700 20px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
  });
  drawText("When upstream bypass reaches {tex:oup_eq1} (no proprietary lock-in),", 1032, 798, {
    font: `600 20px ${FONT_SANS}`, color: PAL.ink, alpha: b4,
  });
  drawText("excess middleware bargaining surplus drops identically to zero.", 1032, 834, {
    font: `700 20px ${FONT_SANS}`, color: PAL.vermilion, alpha: b4,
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
    title: "Case 1: ByteDance Multi-Layer Funnel",
    badge: "THM. 1 & 3 · MULTI-LAYER",
    accent: PAL.amber,
    alpha: b0,
  });
  drawText("ByteDance (Douyin / TikTok) Ecosystem", 96, 180, { font: `700 28px ${FONT_SERIF}`, color: PAL.amber, alpha: b0 });

  // Vertical Stack Architecture
  const layers = [
    { t: "Layer 3 · Indirect Surplus ({tex:Rextra_gt0})", s: "In-app Live Commerce, Local Services & Brand Ads", y: 224, c: PAL.sage },
    { t: "Layer 2 · Shared Attention & Graph Mass {tex:Mt}", s: "Cross-session taste profile & creator network", y: 354, c: PAL.cobalt },
    { t: "Layer 1 · User Acquisition Subsidy", s: "Free content consumption outbids pure-SaaS CAC", y: 484, c: PAL.amber },
  ];
  layers.forEach((ly) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b0);
    drawRoundRect(102, ly.y, 792, 98, 12, PAL.soft, ly.c, 2);
    drawText(ly.t, 128, ly.y + 39, { font: `700 21px ${FONT_SANS}`, color: ly.c });
    drawText(ly.s, 128, ly.y + 74, { font: `400 18px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawArrow(498, 326, 498, 350, PAL.cobalt, 3, 10, b0);
  drawArrow(498, 456, 498, 480, PAL.amber, 3, 10, b0);

  // Whole-Picture Equation + Animated Threshold Bar
  drawRoundRect(102, 608, 792, 266, 12, PAL.amberSoft, PAL.amber, 1.6 * clamp(b0));
  drawText("WHOLE-PICTURE HJB & SKIBA CROSSING", 126, 638, { font: `700 13px ${FONT_MONO}`, color: PAL.amber, alpha: b0 });
  drawTex("f_wp_bd", 498, 692, 745, 72, b0);
  const bdGx = 136, bdGy = 768, bdGw = 724, bdGh = 18;
  ctx.save(); ctx.globalAlpha *= clamp(b0);
  drawRoundRect(bdGx, bdGy, bdGw, bdGh, 9, "rgba(19,23,32,0.12)", PAL.border, 1);
  drawRoundRect(bdGx, bdGy, Math.max(18, bdGw * lerp(0.28, 0.91, clamp(b0))), bdGh, 9, PAL.sage, null, 0);
  const bdThX = bdGx + bdGw * 0.44;
  ctx.strokeStyle = PAL.amber; ctx.lineWidth = 3; ctx.setLineDash([5, 4]);
  ctx.beginPath(); ctx.moveTo(bdThX, bdGy - 8); ctx.lineTo(bdThX, bdGy + bdGh + 8); ctx.stroke(); ctx.setLineDash([]);
  drawText("Threshold {tex:MS_et}", bdThX, bdGy - 14, { font: `700 13.5px ${FONT_SANS}`, color: PAL.amber, align: "center" });
  ctx.restore();
  drawText("{tex:M_gt_MS} & {tex:Rextra_gt0}: Multi-layer LTV outbids single-layer SaaS ({tex:rv_plus_Rextra}).", 498, 824, {
    font: `600 18.5px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b0,
  });
  drawText("{tex:kappa} ↑ lowers {tex:MS} while spillover shifts pricing ceiling above competitors.", 498, 854, {
    font: `500 16px ${FONT_SANS}`, color: PAL.amber, align: "center", alpha: b0,
  });

  // Right Half: Case 2 - Cursor vs Claude Code / Codex (Beats 1, 2, 3)
  drawCard(968, 96, 888, 804, {
    title: "Case 2: Cursor vs. Claude Code & Codex",
    badge: "THM. 2 & T4 · BYPASS",
    accent: PAL.vermilion,
    alpha: b1,
  });
  drawText("Anthropic Claude Code & OpenAI Codex Ship Natively", 1000, 180, { font: `700 26px ${FONT_SERIF}`, color: PAL.vermilion, alpha: b1 });

  drawRoundRect(1012, 224, 348, 108, 12, PAL.cobaltSoft, PAL.cobalt, 2 * clamp(b1));
  drawText("Claude Code / Codex", 1186, 266, { font: `700 21px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b1 });
  drawText("Frontier Native Terminal Agents", 1186, 300, { font: `400 16px ${FONT_SANS}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(1468, 224, 344, 108, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b1));
  drawText("Cursor & Thin Shells", 1640, 266, { font: `700 21px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawText("{tex:Crep_to0} (Weeks to replicate)", 1640, 300, { font: `600 16px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b1 });
  drawArrow(1364, 278, 1464, 278, PAL.vermilion, 3.5, 11, b1);

  // Beat 2: Local Code Repos -> o_up -> 1
  drawRoundRect(1012, 358, 800, 174, 12, PAL.soft, PAL.border, 1.5 * clamp(b2));
  drawText("Why Bypass Efficiency {tex:oup} Collapses Toward 1:", 1040, 396, { font: `700 20.5px ${FONT_SANS}`, color: PAL.ink, alpha: b2 });
  drawWrappedText(
    "Git repositories remain local on developer machines rather than inside a proprietary cloud state graph. Migration cost {tex:Cswitch} approaches zero.",
    1040, 432, 744, 28, { font: `400 18.5px ${FONT_SANS}`, color: PAL.muted, alpha: b2 }
  );

  // Beat 3: Whole-Picture Deterrence Collapse + Animated Shield Meter
  drawRoundRect(1012, 558, 800, 316, 12, PAL.vermilionSoft, PAL.vermilion, 2 * clamp(b3));
  drawText("WHOLE-PICTURE DETERRENCE REVERSAL & BRW COLLAPSE", 1036, 588, { font: `700 13px ${FONT_MONO}`, color: PAL.vermilion, alpha: b3 });
  drawTex("f_wp_cursor", 1412, 646, 750, 74, b3);
  const cuGx = 1048, cuGy = 724, cuGw = 728, cuGh = 18;
  ctx.save(); ctx.globalAlpha *= clamp(b3);
  drawRoundRect(cuGx, cuGy, cuGw, cuGh, 9, "rgba(19,23,32,0.12)", PAL.border, 1);
  drawRoundRect(cuGx, cuGy, Math.max(16, cuGw * lerp(0.68, 0.16, clamp(b3))), cuGh, 9, PAL.vermilion, null, 0);
  const cuThX = cuGx + cuGw * 0.78;
  ctx.strokeStyle = PAL.amber; ctx.lineWidth = 3; ctx.setLineDash([5, 4]);
  ctx.beginPath(); ctx.moveTo(cuThX, cuGy - 8); ctx.lineTo(cuThX, cuGy + cuGh + 8); ctx.stroke(); ctx.setLineDash([]);
  drawText("Upstream Surplus {tex:Rextra_gt0}", cuThX - 10, cuGy - 14, { font: `700 13.5px ${FONT_SANS}`, color: PAL.amber, align: "right" });
  ctx.restore();
  drawText("Routing ({tex:rho_to1}) cannot defend margin once {tex:oup_to1} ({tex:bBRW_to0}).", 1412, 782, {
    font: `700 19.5px ${FONT_SANS}`, color: PAL.vermilion, align: "center", alpha: b3,
  });
  drawText("User subscription dollars pass straight upstream to API inference costs.", 1412, 816, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, align: "center", alpha: b3,
  });
  drawText("Theorem 2 + Lean T4: shallow {tex:Lorder} cannot sustain surplus.", 1412, 850, {
    font: `600 15.5px ${FONT_MONO}`, color: PAL.muted, align: "center", alpha: b3,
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
  drawWrappedText("Twenty years of CUDA kernels & tooling build huge Coase gap {tex:Phi_gap}.", 92, 224, 520, 30, {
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
  drawText("Audited Gross Profit: $3.03B → $97.86B", 352, 352, { font: `700 20px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b1 });
  drawText("32.31× Multiplier  |  47.1% CAGR  |  {tex:R2_exp}", 352, 562, { font: `600 15.5px ${FONT_SANS}`, color: PAL.muted, align: "center", alpha: b1 });

  drawRoundRect(92, 594, 520, 276, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b1));
  drawText("WHOLE-PICTURE CRITICALITY", 112, 622, { font: `700 12.5px ${FONT_MONO}`, color: PAL.sage, alpha: b1 });
  drawTex("f_wp_nvda", 352, 672, 480, 66, b1);
  ctx.save(); ctx.globalAlpha *= clamp(b1);
  drawRoundRect(116, 738, 472, 16, 8, "rgba(19,23,32,0.12)", PAL.border, 1);
  drawRoundRect(116, 738, Math.max(16, 472 * lerp(0.32, 0.94, clamp(b1))), 16, 8, PAL.sage, null, 0);
  ctx.strokeStyle = PAL.amber; ctx.lineWidth = 3; ctx.setLineDash([5, 4]);
  ctx.beginPath(); ctx.moveTo(116 + 472 * 0.42, 730); ctx.lineTo(116 + 472 * 0.42, 762); ctx.stroke(); ctx.setLineDash([]);
  ctx.restore();
  drawWrappedText("Falling $/FLOP ({tex:cdot_lt0}) + {tex:Phi_gap} keeps {tex:Gsec_gg1} (60.5% → 75.0% margin).", 114, 780, 476, 26, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, alpha: b1,
  });

  // Col 2: Apple/Android Deterrence Flip (Beats 2 & 3)
  drawCard(672, 96, 576, 804, {
    title: "Case 4a: Deterrence Flip Shock",
    badge: "GARTNER 2009-13",
    accent: PAL.cobalt,
    alpha: b2,
  });
  drawText("Apple Active Base vs. Android", 700, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.cobalt, alpha: b2 });
  drawWrappedText("Apple anchors downstream services on 2.35B active devices ({tex:oup_ll1}). Earlier, closed OS stacks insulated incumbents with massive {tex:Crep}.", 700, 224, 520, 28, {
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
  drawText("Android Global OS Share Shock ({tex:dC_lt0})", 960, 376, { font: `700 19px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b3 });

  drawRoundRect(700, 594, 520, 276, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b3));
  drawText("WHOLE-PICTURE DETERRENCE FLIP", 720, 622, { font: `700 12.5px ${FONT_MONO}`, color: PAL.cobalt, alpha: b3 });
  drawTex("f_wp_apple", 960, 672, 480, 66, b3);
  ctx.save(); ctx.globalAlpha *= clamp(b3);
  drawRoundRect(724, 738, 472, 16, 8, "rgba(19,23,32,0.12)", PAL.border, 1);
  const apRatio = lerp(0.88, 0.22, clamp(b3));
  drawRoundRect(724, 738, Math.max(16, 472 * apRatio), 16, 8, apRatio > 0.5 ? PAL.cobalt : PAL.vermilion, null, 0);
  ctx.strokeStyle = PAL.amber; ctx.lineWidth = 3; ctx.setLineDash([5, 4]);
  ctx.beginPath(); ctx.moveTo(724 + 472 * 0.55, 730); ctx.lineTo(724 + 472 * 0.55, 762); ctx.stroke(); ctx.setLineDash([]);
  ctx.restore();
  drawWrappedText("Android {tex:Crep_dn} flipped T4 shield, while Apple {tex:oup_ll1} locks 2.35B devices.", 722, 780, 476, 26, {
    font: `500 18px ${FONT_SANS}`, color: PAL.ink, alpha: b3,
  });

  // Col 3: AI Video & World Model Endgame (Beat 4)
  drawCard(1280, 96, 576, 804, {
    title: "Case 4b: Video & World Models",
    badge: "SEC. 7 · ENDGAME",
    accent: PAL.amber,
    alpha: b4,
  });
  drawText("Three Surviving Supercritical Hubs", 1308, 178, { font: `700 28px ${FONT_SERIF}`, color: PAL.amber, alpha: b4 });
  const hubs = [
    { h: "I. Compute & Physics Runtimes", d: "Deterministic solvers & CUDA kernels ({tex:Phi_gap})", c: PAL.cobalt, y: 232 },
    { h: "II. Stateful Scene & Compliance Hubs", d: "Persistent 3D graphs & enterprise audit state ({tex:oup_ll1})", c: PAL.sage, y: 374 },
    { h: "III. Multi-Layer Consumer Funnels", d: "Indirect ad & marketplace LTV ({tex:Rextra_gt0})", c: PAL.amber, y: 516 },
  ];
  hubs.forEach((hb) => {
    ctx.save();
    ctx.globalAlpha *= clamp(b4);
    drawRoundRect(1308, hb.y, 520, 118, 12, PAL.soft, hb.c, 1.8);
    drawText(hb.h, 1330, hb.y + 44, { font: `700 21px ${FONT_SANS}`, color: hb.c });
    drawWrappedText(hb.d, 1330, hb.y + 76, 476, 26, { font: `400 18px ${FONT_SANS}`, color: PAL.ink });
    ctx.restore();
  });
  drawRoundRect(1308, 646, 520, 224, 12, PAL.sageSoft, PAL.sage, 1.5 * clamp(b4));
  drawText("WHOLE-PICTURE RETENTION MOAT", 1328, 672, { font: `700 12.5px ${FONT_MONO}`, color: PAL.sage, alpha: b4 });
  drawTex("f_wp_video", 1568, 720, 480, 62, b4);
  ctx.save(); ctx.globalAlpha *= clamp(b4);
  drawRoundRect(1332, 778, 472, 16, 8, "rgba(19,23,32,0.12)", PAL.border, 1);
  drawRoundRect(1332, 778, Math.max(16, 472 * lerp(0.30, 0.88, clamp(b4))), 16, 8, PAL.sage, null, 0);
  ctx.strokeStyle = PAL.amber; ctx.lineWidth = 3; ctx.setLineDash([5, 4]);
  ctx.beginPath(); ctx.moveTo(1332 + 472 * 0.44, 770); ctx.lineTo(1332 + 472 * 0.44, 802); ctx.stroke(); ctx.setLineDash([]);
  ctx.restore();
  drawText("Models commoditize when downstream owns state!", 1568, 834, {
    font: `700 19px ${FONT_SANS}`, color: PAL.sage, align: "center", alpha: b4,
  });
}

// Scene 6: Theorem 3 Budget-Constrained Two-Layer Dichotomy & Classical Effects
function renderScene06(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  // Top Central Anchor Formula Banner (Beat 0)
  drawCard(64, 96, 1792, 166, {
    title: "Theorem 3: Exact Global Dichotomy for Budget Allocation ({tex:theta1_in01})",
    badge: "SECTION 3.4 · LEAN 13 THMS",
    accent: PAL.cobalt,
    alpha: b0,
  });
  drawTex("f_thm3_dichot", 540, 206, 860, 88, b0);
  drawWrappedText(
    "Diversification outperforms corner focus iff cross-spillover {tex:s_eq_sqrt} strictly exceeds the strongest standalone growth {tex:g1}.",
    1000, 178, 820, 32, { font: `500 21px ${FONT_SERIF}`, color: PAL.ink, alpha: b0 }
  );

  // 3 Unification Cards Side-by-Side (Beats 1, 2, 3)
  const cards = [
    {
      title: "1. Focus vs. Dilution",
      badge: "THM. 3(A)-(B)",
      sub: "Curvature vs. Boundary (Beat 1)",
      tex: "f_eff_net",
      thm: "Thm. 3(a)-(b) · budget_focus_beats_diversification",
      body: "For {tex:c_lt_g1g2}, {tex:rho_t1} is strictly convex. Even in the concave band {tex:concave_band}, boundary slope stays positive so focus {tex:t1star_eq1} wins.",
      col: PAL.vermilion,
      bg: PAL.vermilionSoft,
      rev: b1,
      x: 64,
    },
    {
      title: "2. Diversified Ignition",
      badge: "THM. 3(C)",
      sub: "Conjunctive Takeoff (Beat 2)",
      tex: "f_eff_scale",
      thm: "Thm. 3(c) · budget_diversified_ignition_iff",
      body: "When two standalone subcritical layers ({tex:g1g2_lt1}) share strong spillover {tex:s_ge_ign}, optimal splitting lifts ecosystem {tex:rhostar_ge1}.",
      col: PAL.sage,
      bg: PAL.sageSoft,
      rev: b2,
      x: 672,
    },
    {
      title: "3. Reductions & Scope Limits",
      badge: "PROP. 1 & THM. 3(D)",
      sub: "Classical Limits vs. Exclusions (Beat 3)",
      tex: "f_eff_matthew",
      thm: "Prop. 1 Reductions | Excl: Gen. Games & {tex:gM_lt0}",
      body: "7 Limits: Lerner, Jevons, Coase, Skiba, Network/Scale, Logistic/Matthew, Nash. Excludes general games, {tex:gM_lt0}, & macro GE; {tex:n_ge3} triggers {tex:neg3r2} cycles.",
      col: PAL.amber,
      bg: PAL.amberSoft,
      rev: b3,
      x: 1280,
    },
  ];

  cards.forEach((cd, idx) => {
    drawCard(cd.x, 290, 576, 610, {
      title: cd.title,
      badge: cd.badge,
      accent: cd.col,
      alpha: cd.rev,
    });
    drawText(cd.sub, cd.x + 28, 366, { font: `700 18.5px ${FONT_SANS}`, color: cd.col, alpha: cd.rev });
    drawRoundRect(cd.x + 28, 392, 520, 108, 12, cd.bg, cd.col, 1.5 * clamp(cd.rev));
    drawTex(cd.tex, cd.x + 288, 446, 480, 82, cd.rev);
    drawWrappedText(cd.body, cd.x + 28, 526, 520, 25, { font: `400 17px ${FONT_SANS}`, color: PAL.ink, alpha: cd.rev });

    // Quantitative Theorem 3 mini-plots inside y=634..800
    ctx.save();
    ctx.globalAlpha *= clamp(cd.rev);
    const px0 = cd.x + 28, py0 = 636, pw0 = 520, ph0 = 160;
    drawRoundRect(px0, py0, pw0, ph0, 10, PAL.soft, PAL.border, 1.2);
    if (idx === 0) {
      // rho(theta1) focus vs interior split
      const ax = px0 + 48, ay = py0 + 136, aw = 432, ah = 104;
      drawArrow(ax, ay, ax + aw, ay, PAL.muted, 1.5, 6, 1);
      drawArrow(ax, ay, ax, ay - ah, PAL.muted, 1.5, 6, 1);
      [[0.40, PAL.vermilion], [0.65, PAL.amber], [0.95, PAL.sage]].forEach(([sv, col]) => {
        ctx.beginPath();
        for (let k = 0; k <= 36; k++) {
          const th1 = k / 36, a = 1 - th1, tr = 0.7 * th1 + 0.45 * a;
          const det = 0.7 * 0.45 * th1 * a - sv * sv * th1 * a;
          const rv = 0.5 * (tr + Math.sqrt(Math.max(0, tr * tr - 4 * det)));
          const x1 = ax + th1 * (aw - 14), y1 = ay - ((rv - 0.35) / 0.55) * (ah - 14);
          k === 0 ? ctx.moveTo(x1, y1) : ctx.lineTo(x1, y1);
        }
        ctx.strokeStyle = col; ctx.lineWidth = 3; ctx.stroke();
      });
      drawText("{tex:rho_t1}", ax + 10, ay - ah + 14, { font: `600 13.5px ${FONT_SANS}`, color: PAL.muted });
      drawText("{tex:theta1_in01}", ax + aw - 12, ay + 16, { font: `600 13.5px ${FONT_SANS}`, color: PAL.muted, align: "right" });
      drawText("{tex:s_095}", px0 + 265, py0 + 36, { font: `700 13.5px ${FONT_SANS}`, color: PAL.sage });
      drawText("{tex:s_065}", px0 + 355, py0 + 72, { font: `700 13.5px ${FONT_SANS}`, color: PAL.amber });
      drawText("{tex:s_040}", px0 + 220, py0 + 122, { font: `700 13.5px ${FONT_SANS}`, color: PAL.vermilion });
    } else if (idx === 1) {
      // (g2, s) Parameter Plane Dichotomy
      const ax = px0 + 54, ay = py0 + 136, aw = 426, ah = 104;
      const gx = (g2) => ax + (g2 / 0.7) * (aw - 20);
      const sy = (sv) => ay - (sv / 1.48) * (ah - 8);
      ctx.fillStyle = "rgba(180,67,44,0.16)";
      ctx.fillRect(ax, sy(0.70), aw - 20, ay - sy(0.70));
      ctx.fillStyle = "rgba(46,111,94,0.18)";
      ctx.beginPath();
      ctx.moveTo(gx(0), sy(1.48));
      for (let k = 0; k <= 20; k++) {
        const g2v = (k / 20) * 0.70;
        const sign = 1 + Math.sqrt((1 - 0.70) * (1 - g2v));
        ctx.lineTo(gx(g2v), sy(Math.min(1.48, sign)));
      }
      ctx.lineTo(gx(0.70), sy(1.48));
      ctx.closePath(); ctx.fill();
      ctx.beginPath();
      for (let k = 0; k <= 20; k++) {
        const g2v = (k / 20) * 0.70, sign = 1 + Math.sqrt((1 - 0.70) * (1 - g2v));
        k === 0 ? ctx.moveTo(gx(g2v), sy(sign)) : ctx.lineTo(gx(g2v), sy(sign));
      }
      ctx.strokeStyle = PAL.sage; ctx.lineWidth = 2.8; ctx.stroke();
      ctx.beginPath(); ctx.moveTo(ax, sy(0.70)); ctx.lineTo(gx(0.70), sy(0.70));
      ctx.strokeStyle = PAL.vermilion; ctx.lineWidth = 2.2; ctx.stroke();
      drawArrow(ax, ay, ax + aw, ay, PAL.muted, 1.5, 6, 1);
      drawArrow(ax, ay, ax, ay - ah, PAL.muted, 1.5, 6, 1);
      drawText("{tex:rhostar_ge1} Ignition", gx(0.52), sy(1.36), { font: `700 13.5px ${FONT_SANS}`, color: PAL.sage, align: "center" });
      drawText("Interior Split ({tex:s_gt_g1})", gx(0.35), sy(0.88), { font: `600 13.5px ${FONT_SANS}`, color: PAL.cobalt, align: "center" });
      drawText("Focus Trap ({tex:t1star_eq1})", gx(0.35), sy(0.32), { font: `700 13.5px ${FONT_SANS}`, color: PAL.vermilion, align: "center" });
      drawText("{tex:g2}", ax + aw - 10, ay + 16, { font: `600 13.5px ${FONT_SANS}`, color: PAL.muted, align: "right" });
    } else {
      // n=2 Real Eigenvalues vs n>=3 Complex Cycle Roots
      const c1x = px0 + 132, cy = py0 + 82;
      drawArrow(c1x - 90, cy, c1x + 90, cy, PAL.muted, 1.4, 5, 1);
      drawArrow(c1x, cy + 54, c1x, cy - 54, PAL.muted, 1.4, 5, 1);
      ctx.fillStyle = PAL.cobalt; ctx.beginPath(); ctx.arc(c1x - 42, cy, 6, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = PAL.cobalt; ctx.beginPath(); ctx.arc(c1x + 56, cy, 6, 0, Math.PI * 2); ctx.fill();
      drawText("{tex:n_2}: Pure Real", c1x, py0 + 26, { font: `700 14px ${FONT_SANS}`, color: PAL.cobalt, align: "center" });
      drawText("No cycle oscillations", c1x, py0 + 146, { font: `500 13px ${FONT_SANS}`, color: PAL.muted, align: "center" });

      const c2x = px0 + 392;
      drawArrow(c2x - 90, cy, c2x + 90, cy, PAL.muted, 1.4, 5, 1);
      drawArrow(c2x, cy + 54, c2x, cy - 54, PAL.muted, 1.4, 5, 1);
      ctx.beginPath(); ctx.arc(c2x, cy, 42, 0, Math.PI * 2); ctx.strokeStyle = "rgba(146,64,14,0.35)"; ctx.lineWidth = 1.6; ctx.stroke();
      const angs = [0, (2 * Math.PI) / 3, (4 * Math.PI) / 3];
      ctx.beginPath();
      angs.forEach((ag, k) => {
        const px = c2x + 42 * Math.cos(ag), py = cy - 42 * Math.sin(ag);
        k === 0 ? ctx.moveTo(px, py) : ctx.lineTo(px, py);
      });
      ctx.closePath(); ctx.strokeStyle = PAL.amber; ctx.lineWidth = 1.8; ctx.stroke();
      angs.forEach((ag) => { ctx.fillStyle = PAL.vermilion; ctx.beginPath(); ctx.arc(c2x + 42 * Math.cos(ag), cy - 42 * Math.sin(ag), 5.5, 0, Math.PI * 2); ctx.fill(); });
      drawText("{tex:n_ge3}: Complex Roots", c2x, py0 + 26, { font: `700 14px ${FONT_SANS}`, color: PAL.amber, align: "center" });
      drawText("Oscillation band ({tex:neg3r2})", c2x, py0 + 146, { font: `600 13px ${FONT_SANS}`, color: PAL.vermilion, align: "center" });
    }
    ctx.restore();

    drawRoundRect(cd.x + 28, 814, 520, 56, 8, PAL.soft, PAL.border, 1);
    drawText(cd.thm, cd.x + 288, 848, { font: `700 11px ${FONT_MONO}`, color: cd.col, align: "center", alpha: cd.rev });
  });
}

// Scene 7: Mechanized Lean 4 Audit & 82-Firm Empirical SEC Verdict (ending hold)
function renderScene07(t, st) {
  const b0 = beatReveal(0, st.bIdx, st.bProg);
  const b1 = beatReveal(1, st.bIdx, st.bProg);
  const b2 = beatReveal(2, st.bIdx, st.bProg);
  const b3 = beatReveal(3, st.bIdx, st.bProg);

  const isEndingHold = st.bIdx === st.beatCount - 1 && t > st.speechEnd;
  const chromeFade = isEndingHold ? clamp(1 - (t - st.speechEnd) / 0.35) : 1;

  // Left: Lean 4 Kernel Audit Card (Beat 0)
  drawCard(64, 96, 868, 540, {
    title: "Mechanized Verification in Lean 4.36.0",
    badge: "ZERO SORRY · ZERO MATHLIB",
    accent: PAL.cobalt,
    alpha: b0,
  });
  const stats = [
    { val: "177", lbl: "Total Lean 4 Declarations", col: PAL.cobalt },
    { val: "87", lbl: "#print axioms Audited", col: PAL.sage },
    { val: "85", lbl: "Axiom-Free Parametric Proofs", col: PAL.amber },
    { val: "Rat", lbl: "Ordered-Field Consistency", col: PAL.sage },
  ];
  stats.forEach((s, idx) => {
    const col = idx % 2;
    const row = Math.floor(idx / 2);
    const sx = 96 + col * 412;
    const sy = 178 + row * 124;
    ctx.save();
    ctx.globalAlpha *= clamp(b0);
    drawRoundRect(sx, sy, 392, 104, 12, PAL.soft, PAL.border, 1.4);
    drawText(s.val, sx + 22, sy + 56, { font: `700 36px ${FONT_MONO}`, color: s.col });
    drawText(s.lbl, sx + 106, sy + 52, { font: `600 16px ${FONT_SANS}`, color: PAL.ink });
    drawText("Lemma 1, Prop. 1, Thms 2-3 & C1-C5", sx + 106, sy + 78, { font: `500 12.5px ${FONT_MONO}`, color: PAL.muted });
    ctx.restore();
  });
  drawRoundRect(96, 444, 804, 158, 12, PAL.cobaltSoft, PAL.cobalt, 1.5 * clamp(b0));
  drawTex("f_rat", 498, 502, 740, 62, b0);
  drawText("Parametric theorems use [] or [propext]; zero Classical.choice or external Mathlib.", 498, 574, {
    font: `600 17px ${FONT_SANS}`, color: PAL.cobalt, align: "center", alpha: b0,
  });

  // Right: Empirical SEC 82-Firm Panel Validation (Beats 1 & 2)
  drawCard(968, 96, 888, 540, {
    title: "82-Firm Post-ASC 606 SEC EDGAR Panel (2,317 Qtrs)",
    badge: "MODULE A + MODULE B",
    accent: PAL.sage,
    alpha: b1,
  });
  const rows = [
    { e: "Mod. A · YoY HPJ", reg: "Billings {tex:B_eq_QdM}", mult: "{tex:kappa_0078}", fit: "{tex:p_0012} | {tex:rho_0861} [0.66, 0.97]", c: PAL.cobalt, rev: b1 },
    { e: "Mod. A · Paired TY", reg: "{tex:H0_gQ_gB}", mult: "{tex:p_0005}", fit: "ASC 606 amortization separation", c: PAL.amber, rev: b1 },
    { e: "Mod. B · Base Tri.", reg: "{tex:Exp_LowBuf}", mult: "-2.81 pp", fit: "WCB {tex:p_0009} (48/48 < 0)", c: PAL.vermilion, rev: b2 },
    { e: "Mod. B · Controls", reg: "+Usage/SMB/OpM", mult: "Suggestive", fit: "WCB {tex:p_0132} | {tex:Mbar_le}", c: PAL.muted, rev: b2 },
    { e: "Distress + App. C", reg: "CHGG/YEXT/VERI", mult: "3/25 vs 0/57", fit: "Fisher {tex:p_0026} | GSADF {tex:p_025}", c: PAL.sage, rev: b2 },
  ];
  rows.forEach((r, idx) => {
    const ry = 186 + idx * 84;
    ctx.save();
    ctx.globalAlpha *= clamp(r.rev);
    drawRoundRect(1000, ry, 824, 68, 10, PAL.soft, r.c, 1.4);
    drawText(r.e, 1018, ry + 41, { font: `700 16.5px ${FONT_SANS}`, color: PAL.ink });
    drawText(r.reg, 1192, ry + 41, { font: `600 15px ${FONT_SANS}`, color: r.c });
    drawText(r.mult, 1435, ry + 41, { font: `700 16.5px ${FONT_SANS}`, color: r.c, align: "center" });
    drawText(r.fit, 1808, ry + 41, { font: `500 14px ${FONT_SANS}`, color: PAL.muted, align: "right" });
    ctx.restore();
  });

  // Bottom Full-Width Ending Card (Beat 3 + Hold)
  drawCard(64, 664, 1792, 236, {
    title: "Strategic Verdict: Critical-Mass Discipline & Expansion Threshold",
    badge: "VERIFIED VERDICT",
    accent: PAL.sage,
    alpha: b3,
  });
  drawRoundRect(96, 744, 836, 124, 12, PAL.sageSoft, PAL.sage, 1.8 * clamp(b3));
  drawText("1. Clear {tex:MS_et} via Retained State {tex:theta}", 124, 792, { font: `700 22.5px ${FONT_SANS}`, color: PAL.sage, alpha: b3 });
  drawText("Subsidize below cost only when {tex:kpsi_gt_inva} clears durable critical mass.", 124, 834, { font: `400 18.5px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

  drawRoundRect(988, 744, 836, 124, 12, PAL.cobaltSoft, PAL.cobalt, 1.8 * clamp(b3));
  drawText("2. Focus Layer 1 Until Cross-Spillover {tex:s_gt_g1}", 1016, 792, { font: `700 22.5px ${FONT_SANS}`, color: PAL.cobalt, alpha: b3 });
  drawText("Separate Implied Billings from GAAP amortization before expanding to Layer 2.", 1016, 834, { font: `400 18.5px ${FONT_SANS}`, color: PAL.ink, alpha: b3 });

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
  const [tlResp, inlineMetaResp] = await Promise.all([
    fetch("./timeline.json"),
    fetch("./assets/tex_inline/manifest.json"),
  ]);
  timeline = await tlResp.json();
  inlineTexMeta = await inlineMetaResp.json();
  await Promise.all([
    ...TEX_KEYS.map(async (k) => {
      texImgs[k] = await loadImage(`./assets/tex/${k}.png`);
    }),
    ...Object.entries(inlineTexMeta).map(async ([k, meta]) => {
      inlineTexImgs[k] = await loadImage(`./assets/tex_inline/${meta.file}`);
    }),
  ]);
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

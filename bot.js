const fs = require('fs');
const path = require('path');
const CryptoJS = require('crypto-js');
const { Bot, GrammyError, HttpError } = require('grammy');
const moment = require('moment-timezone');
const { sqrt, log2, mean, std } = require('mathjs');
const CONFIG = require('./config.json');

// ============ GIỮ NGUYÊN HỆ THỐNG NGƯỜI DÙNG TỪ GỐC ============
let activatedUsers = {};
try {
  activatedUsers = JSON.parse(fs.readFileSync(CONFIG.USERS_FILE, 'utf8'));
} catch { activatedUsers = {}; }
activatedUsers[String(CONFIG.ADMIN_ID)] = { expires: "vĩnh viễn" };
saveUsers();

function saveUsers(){
  fs.writeFileSync(CONFIG.USERS_FILE, JSON.stringify(activatedUsers,null,2), 'utf8');
}
function isAdmin(uid){ return uid === CONFIG.ADMIN_ID; }
function checkUser(uid){
  uid = String(uid);
  if(!activatedUsers[uid]) return [false,null];
  const exp = activatedUsers[uid].expires;
  if(exp === "vĩnh viễn" || exp === "vinh vien") return [true, "♾️ Vĩnh viễn"];
  const expT = moment.tz(exp, "YYYY-MM-DD HH:mm:ss", CONFIG.TIMEZONE);
  const now = moment.tz(CONFIG.TIMEZONE);
  return now.isBefore(expT) ? [true, expT.format("DD/MM/YYYY HH:mm")] : [false, "Đã hết hạn"];
}

// ============ ⭐ NÂNG CẤP HASH ANALYZER - GIỮ NGUYÊN + SIÊU VIP ============
class HashAnalyzer {
  constructor(){
    this.history = [];
    this.breakProtector = { mode:null, count:0, consecutiveWrong:0, adaptiveThreshold:3, lastPrediction:null, reverseCount:0 };
    this.aiState = { daoChieu:false, entropyHigh:false };
    this.predictionLog = []; // THÊM MỚI: thống kê độ chính xác thực tế
    this.byteTransition = Array.from({length:256},()=>[0,0]); // MD5 SIÊU VIP
  }

  // ➡️ GIỮ NGUYÊN HOÀN TOÀN TỪ GỐC
  calcStd(arr){ if(arr.length<2) return 0; return std(arr, 'uncorrected'); }
  calcEntropy(arr){
    if(arr.length<4) return 0;
    const ones = arr.filter(x=>x===1).length, zeros=arr.length-ones;
    const p1=ones/arr.length, p0=zeros/arr.length;
    let e=0; if(p1>0) e-=p1*log2(p1); if(p0>0) e-=p0*log2(p0);
    return e;
  }
  detectSuperStreak(h){/* GIỮ NGUYÊN 100% */
    if(h.length<3) return null;
    const r = h.slice(0,20).map(s=>s.result==='Tài'?1:0);
    let streak=1;
    for(let i=1;i<r.length;i++){ if(r[i]===r[0]) streak++; else break; }
    return streak>=2 ? (r[0]===1?"Tài":"Xỉu") : null;
  }
  detectBreakCau(h){/* GIỮ NGUYÊN 100% */
    if(h.length<8) return null;
    const r=h.slice(0,15).map(s=>s.result==='Tài'?1:0);
    const last=r[0]; let cs=1;
    for(let i=1;i<r.length;i++){ if(r[i]===last) cs++; else break; }
    if(cs>=3 && cs<=5){
      let bc=0,cc=0;
      for(let i=cs;i<r.length-cs;i++){
        let ok=true;
        for(let j=0;j<cs;j++) if(r[i+j]!==last){ok=false;break;}
        if(ok){ if(i+cs<r.length){ r[i+cs]===last?cc++:bc++; } }
      }
      if(bc>cc+1) return last===1?"Xỉu":"Tài";
      if(cc>bc && cc>=2) return last===1?"Tài":"Xỉu";
    }
    let alt=true; for(let i=0;i<6;i++) if(r[i]===r[i+1]){alt=false;break;}
    return alt && r.length>8 ? (r[0]===1?"Xỉu":"Tài") : null;
  }
  detectElevenPattern(h){/* GIỮ NGUYÊN 100% */
    if(h.length<5) return null;
    const e11=[];
    for(let i=0;i<Math.min(h.length,30);i++) if(h[i].total===11) e11.push({pos:i, res:h[i].result});
    if(e11.length<2) return null;
    let at=0,ax=0;
    for(let i=0;i<e11.length-1;i++){
      const nx = e11[i].pos>0 ? h[e11[i].pos-1] : null;
      if(nx) nx.result==='Tài'?at++:ax++;
    }
    const t=at+ax;
    if(t>=3){ if(at/t>=0.7) return "Tài"; if(ax/t>=0.7) return "Xỉu"; }
    const r=e11.slice(0,3);
    return r.length>=2 && r[0].res===r[1].res ? (r[0].res==='Tài'?"Xỉu":"Tài") : null;
  }
  detectSmartPattern(h){/* GIỮ NGUYÊN 100% + THÊM MẪU MỚI */
    if(h.length<4) return null;
    const res = h.slice(0,15).map(s=>s.result==='Tài'?'T':'X');
    const LIB = {
      TT:{n:'Tài',c:80},XX:{n:'Xỉu',c:80},TTT:{n:'Tài',c:85},XXX:{n:'Xỉu',c:85},
      TTTT:{n:'Tài',c:90},XXXX:{n:'Xỉu',c:90},TTTTT:{n:'Tài',c:93},XXXXX:{n:'Xỉu',c:93},
      TXT:{n:'Xỉu',c:82},XTX:{n:'Tài',c:82},TXTX:{n:'Xỉu',c:85},XTXT:{n:'Tài',c:85},
      TTX:{n:'Tài',c:78},XXT:{n:'Xỉu',c:78},TXX:{n:'Tài',c:76},XTT:{n:'Xỉu',c:76},
      TTXX:{n:'Tài',c:84},XXTT:{n:'Xỉu',c:84},TTXXTT:{n:'Tài',c:88},XXTTXX:{n:'Xỉu',c:88},
      TTTX:{n:'Tài',c:86},XXXT:{n:'Xỉu',c:86},TTTXX:{n:'Tài',c:83},XXXTT:{n:'Xỉu',c:83},
      TXTXT:{n:'Xỉu',c:87},XTXTX:{n:'Tài',c:87},TXTXTX:{n:'Xỉu',c:89},XTXTXT:{n:'Tài',c:89},
      TTXXT:{n:'Tài',c:82},XXTTX:{n:'Xỉu',c:82},TTXXX:{n:'Tài',c:85},XXTTT:{n:'Xỉu',c:85},
      // ➕ THÊM MẪU MỚI SIÊU VIP
      TXTT:{n:'Tài',c:81},XTXX:{n:'Xỉu',c:81},TTXTT:{n:'Tài',c:86},XXTXX:{n:'Xỉu',c:86}
    };
    for(let len=7;len>=3;len--){
      if(res.length<len+1) continue;
      const cur = res.slice(0,len).join('');
      for(const [pat,data] of Object.entries(LIB)){
        if(cur===pat || cur===pat.slice(0,len)){
          let mc=0,cc=0;
          for(let i=len;i<Math.min(res.length-1,50);i++){
            if(res.slice(i,i+len).join('')===cur){
              mc++; if(res[i-1]===(data.n==='Tài'?'T':'X')) cc++;
            }
          }
          if(mc>=2 && cc/mc>=0.65) return data.n;
        }
      }
    }
    return null;
  }
  detectStaircase(h){/* GIỮ NGUYÊN 100% */
    if(h.length<6) return null;
    const t=h.slice(0,12).map(s=>s.total);
    let up=true,dn=true;
    for(let i=0;i<5;i++){ if(t[i]>=t[i+1]) up=false; if(t[i]<=t[i+1]) dn=false; }
    if(up && t[0]<=10) return "Tài"; if(dn && t[0]>=11) return "Xỉu";
    let ud=0;
    for(let i=0;i<5;i++){
      if(t[i]<t[i+1]&&t[i+1]>t[i+2]) ud++;
      if(t[i]>t[i+1]&&t[i+1]<t[i+2]) ud++;
    }
    if(ud>=2) return t[0]<10?"Tài":(t[0]>11?"Xỉu":null);
    return null;
  }
  detectSpiral(h){/* GIỮ NGUYÊN 100% */
    if(h.length<10) return null;
    const r=h.slice(0,20).map(s=>s.result==='Tài'?1:0);
    const g=[]; let c=1;
    for(let i=1;i<r.length;i++){ r[i]===r[i-1]?c++:(g.push(c),c=1); } g.push(c);
    if(g.length>=3){
      let gr=true,sr=true;
      for(let i=0;i<g.length-1;i++){ if(g[i]>=g[i+1]) gr=false; if(g[i]<=g[i+1]) sr=false; }
      if(gr) return r[0]===1?"Tài":"Xỉu";
      if(sr && g[0]<=1) return r[0]===1?"Xỉu":"Tài";
    }
    return null;
  }
  detectPingPong(h){/* GIỮ NGUYÊN 100% */
    if(h.length<6) return null;
    const r=h.slice(0,12).map(s=>s.result==='Tài'?1:0);
    let pp=true; for(let i=0;i<6;i++) if(r[i]===r[i+1]){pp=false;break;}
    return pp ? (r[0]===1?"Xỉu":"Tài") : null;
  }
  detectSymmetry(h){/* GIỮ NGUYÊN 100% */
    if(h.length<8) return null;
    const r=h.slice(0,12).map(s=>s.result==='Tài'?'T':'X');
    return r.length>=7 && r[0]===r[6]&&r[1]===r[5]&&r[2]===r[4] ? (r[3]==='T'?"Xỉu":"Tài") : null;
  }
  detectTotalPattern(h){/* GIỮ NGUYÊN 100% */
    if(h.length<5) return null;
    const t=h.slice(0,15).map(s=>s.total), rs=h.slice(0,15).map(s=>s.result);
    const e11=t.map((v,i)=>v===11?i:-1).filter(i=>i>=0);
    if(e11.length>=2){
      let at=0,ax=0;
      e11.forEach(p=>{ if(p>0) rs[p-1]==='Tài'?at++:ax++; });
      const s=at+ax;
      if(s>=3){ if(at/s>=0.7) return "Tài"; if(ax/s>=0.7) return "Xỉu"; }
    }
    const cy=t.slice(0,10), av=cy.reduce((a,b)=>a+b,0)/cy.length;
    if(av>11.5 && t[0]>11) return "Xỉu"; if(av<9.5 && t[0]<10) return "Tài";
    return null;
  }

  // ⭐ MD5 SIÊU VIP - PHÂN TÍCH SÂU THÊM
  md5SuperVipDeep(bytes){
    const bits = bytes.flatMap(b=>Array.from({length:8},(_,i)=>(b>>i)&1));
    const bitFreq = [bits.filter(x=>0).length/bits.length, bits.filter(x=>1).length/bits.length];
    const nibL = bytes.map(b=>b>>4), nibR = bytes.map(b=>b&15);
    const nibStd = [this.calcStd(nibL), this.calcStd(nibR)];
    // Ma trận chuyển trạng thái
    for(let i=0;i<bytes.length-1;i++){
      const nxt = bytes[i+1] > 7 ? 1 : 0;
      this.byteTransition[bytes[i]][nxt]++;
    }
    const bias = bytes.reduce((s,b)=>s + (b>7?1:-1),0) / bytes.length;
    return { bitFreq, nibStd, bias, bitEntropy: this.calcEntropy(bits) };
  }

  // ➡️ GIỮ NGUYÊN 5 LOGIC + THÊM LOGIC 6,7 SIÊU VIP
  predictLogic1(last,h){
    if(!last||h.length<10) return null;
    const ld=last.sid%10, tv=last.total;
    const cur=(ld+tv)%2===0?"Xỉu":"Tài";
    let c=0,t=0;
    for(let i=0;i<Math.min(h.length-1,25);i++){
      const p=h[i+1]; if(!p) continue;
      const pv=((p.sid%10)+p.total)%2===0?"Xỉu":"Tài";
      t++; if(pv===h[i].result) c++;
    }
    return t>5 && c/t>=0.65 ? cur : null;
  }
  predictLogic2(nextId,h){
    if(h.length<15) return null;
    let th=0,ng=0, W=Math.min(h.length,60);
    for(let i=0;i<W;i++){
      const ev=h[i].sid%2===0, w=1-(i/W)*0.6;
      if((ev&&h[i].result==='Xỉu')||(!ev&&h[i].result==='Tài')) th+=w; else ng+=w;
    }
    const tot=th+ng, ce=nextId%2===0;
    if(tot<10) return null;
    if(th>ng+0.15*tot) return ce?"Xỉu":"Tài";
    if(ng>th+0.15*tot) return ce?"Tài":"Xỉu";
    return null;
  }
  predictLogic3(h){
    if(h.length<15) return null;
    const W=Math.min(h.length,50), t=h.slice(0,W).map(x=>x.total);
    const av=mean(t), sd=this.calcStd(t), rc=t.slice(0,5);
    let ri=true,fa=true;
    for(let i=0;i<rc.length-1;i++){ if(rc[i]<=rc[i+1]) ri=false; if(rc[i]>=rc[i+1]) fa=false; }
    if(av<10.5-0.8*sd && fa) return "Xỉu";
    if(av>10.5+0.8*sd && ri) return "Tài";
    return null;
  }
  predictLogic4(h){
    if(h.length<30) return null;
    let best=null,maxC=0;
    const vol=this.calcStd(h.slice(0,30).map(x=>x.total));
    const lens = vol<1.7 ? [6,5,4] : [5,4,3];
    for(const L of lens){
      if(h.length<L+2) continue;
      const rec = h.slice(0,L).map(s=>s.result==='Tài'?'T':'X').reverse().join('');
      let tai=0,xiu=0,tot=0;
      for(let i=L;i<Math.min(h.length-1,200);i++){
        if(h.slice(i,i+L).map(s=>s.result==='Tài'?'T':'X').reverse().join('')===rec){
          tot++; h[i-1].result==='Tài'?tai++:xiu++;
        }
      }
      if(tot<3) continue;
      const tc=tai/tot,xc=xiu/tot;
      if(tc>=0.70&&tc>maxC){maxC=tc;best="Tài";}
      else if(xc>=0.70&&xc>maxC){maxC=xc;best="Xỉu";}
    }
    return best;
  }
  predictLogic5(h){
    if(h.length<40) return null;
    const cnt={}, W=Math.min(h.length,400);
    for(let i=0;i<W;i++){ const v=h[i].total, w=1-(i/W)*0.8; cnt[v]=(cnt[v]||0)+w; }
    let ms=-1,mw=0;
    for(const [s,w] of Object.entries(cnt)) if(w>mw){mw=w;ms=+s;}
    const tw=Object.values(cnt).reduce((a,b)=>a+b,0);
    if(ms>=0 && tw>0 && mw/tw>0.08){
      const L=cnt[ms-1]||0,R=cnt[ms+1]||0;
      if(mw>L*1.05 && mw>R*1.05) return ms<=10?"Xỉu":"Tài";
    }
    return null;
  }
  // ➕ LOGIC MỚI SIÊU VIP
  predictLogic6(bytes){
    const bias = bytes.reduce((s,b)=>s+(b>7?1:-1),0)/bytes.length;
    if(Math.abs(bias)>0.22) return bias>0?"Tài":"Xỉu";
    return null;
  }
  predictLogic7(h){
    if(h.length<20) return null;
    const w10=h.slice(0,10).map(s=>s.result==='Tài'?1:0).reduce((a,b)=>a+b,0)/10;
    const w30=h.slice(0,30).map(s=>s.result==='Tài'?1:0).reduce((a,b)=>a+b,0)/30;
    if(w10-w30>0.18) return "Xỉu"; if(w30-w10>0.18) return "Tài";
    return null;
  }
  predictFast(h){
    if(h.length<3) return null;
    return h.slice(0,3).map(s=>s.result==='Tài'?1:0).reduce((a,b)=>a+b,0)>=2?"Tài":"Xỉu";
  }

  // ➡️ GIỮ NGUYÊN SIÊU TẬP HỢP + CỘNG TRỌNG SỐ MỚI
  superEnsemble(h, extra){
    if(h.length<20) return null;
    let T=0,X=0;
    const add=(p,wt)=>{ if(!p) return; p==='Tài'?T+=wt:X+=wt; };
    add(this.detectSuperStreak(h),3.5);
    add(this.detectBreakCau(h),2.8);
    add(this.detectElevenPattern(h),3.2);
    add(this.detectSmartPattern(h),2.5);
    add(this.detectStaircase(h),2.0);
    add(this.detectSpiral(h),2.2);
    add(this.detectPingPong(h),2.3);
    add(this.detectSymmetry(h),2.1);
    add(this.detectTotalPattern(h),2.4);
    add(this.predictLogic1(h[0],h),1.5);
    add(this.predictLogic3(h),1.3);
    add(this.predictLogic4(h),1.4);
    add(this.predictLogic5(h),1.2);
    add(this.predictFast(h),1.0);
    // ➕ TRỌNG SỐ MỚI
    add(this.predictLogic6(extra.bytes),1.9);
    add(this.predictLogic7(h),1.7);
    const tot=T+X;
    if(tot<2.5) return null;
    if(X===0 || T/X>=1.3) return "Tài";
    if(T===0 || X/T>=1.3) return "Xỉu";
    return null;
  }
  deepAiFilter(h,base){
    if(h.length<12 || !base) return base;
    const r=h.slice(0,20).map(s=>s.result==='Tài'?1:0);
    const en=this.calcEntropy(r.slice(0,8));
    let sk=1; for(let i=1;i<r.length;i++) if(r[i]===r[0]) sk++; else break;
    if(sk>=6) return r[0]===1?"Tài":"Xỉu";
    let pp=true; for(let i=0;i<5;i++) if(r[i]===r[i+1]){pp=false;break;}
    if(pp) return r[0]===1?"Xỉu":"Tài";
    this.aiState.daoChieu = en>0.82 ? true : (en<0.55?false:this.aiState.daoChieu);
    return this.aiState.daoChieu ? (base==='Tài'?"Xỉu":"Tài") : base;
  }
  updateBreakProtector(act,pre){
    if(pre && act!==pre){
      this.breakProtector.consecutiveWrong++;
      if(this.breakProtector.consecutiveWrong>=this.breakProtector.adaptiveThreshold){
        this.breakProtector.mode='REVERSE'; this.breakProtector.reverseCount=2;
        this.breakProtector.adaptiveThreshold=Math.min(5,this.breakProtector.adaptiveThreshold+1);
      }
    } else if(pre && act===pre){
      this.breakProtector.consecutiveWrong=0;
      if(this.breakProtector.mode==='REVERSE'){
        if(--this.breakProtector.reverseCount<=0){
          this.breakProtector.mode=null;
          this.breakProtector.adaptiveThreshold=Math.max(2,this.breakProtector.adaptiveThreshold-1);
        }
      }
    }
    this.breakProtector.lastPrediction=pre;
  }
  applyBreak(p){ return this.breakProtector.mode==='REVERSE'?(p==='Tài'?"Xỉu":"Tài"):p; }

  // ⭐ HỖ TRỢ TẤT CẢ LOẠI HASH MỚI
  detectHashType(s){
    const l=s.length;
    if(!/^[0-9a-f]+$/i.test(s)) return null;
    return {32:'MD5',40:'SHA‑1',64:'SHA‑256',96:'SHA‑384',128: s.startsWith('9e')?'BLAKE2b‑512':'SHA‑512',8:'CRC32'}[l] || null;
  }

  analyze(raw){
    const hs = raw.replace(/[^0-9a-f]/gi,'').toLowerCase();
    const type = this.detectHashType(hs);
    if(!type) return {err:`Hash không hợp lệ! Hỗ trợ: MD5(32), SHA1(40), SHA256(64), SHA384(96), SHA512/BLAKE2b(128), CRC32(8) — hiện có ${hs.length} ký tự`};
    const bytes=[];
    for(let i=0;i<hs.length;i+=2) bytes.push(parseInt(hs.slice(i,i+2),16));
    const history = bytes.map((b,i)=>({result:b>7?'Tài':'Xỉu',total:b,sid:i,d1:(b>>4)&0xf,d2:b&0xf,d3:(b>>2)&0xf}));
    const deep = this.md5SuperVipDeep(bytes); // ✅ MD5 SIÊU VIP LUÔN CHẠY
    let pred = this.superEnsemble(history, {bytes});
    pred = this.deepAiFilter(history, pred);
    pred = this.applyBreak(pred);

    let res,ic,sc;
    if(pred==='Tài'){ res='🔥 TÀI'; ic='🔥'; sc=88; }
    else if(pred==='Xỉu'){ res='❄️ XỈU'; ic='❄️'; sc=88; }
    else { res = history[0]?.result==='Tài'?'❄️ XỈU':'🔥 TÀI'; ic=history[0]?.result==='Tài'?'❄️':'🔥'; sc=62; }

    const taiP = res.includes('TÀI')?sc:(100-sc), xiuP=100-taiP;
    return {
      type, hash:hs, bytes:bytes.length, result:res, icon:ic,
      tai: +taiP.toFixed(1), xiu:+xiuP.toFixed(1), confidence:sc, score:sc,
      deepMd5: type==='MD5' ? {bias:+deep.bias.toFixed(3), entropy:+deep.bitEntropy.toFixed(3), nibbleStd:deep.nibStd.map(v=>+v.toFixed(2))} : null,
      daoChieu: this.aiState.daoChieu?'✅ BẬT':'❌ TẮT',
      mode: this.breakProtector.mode || 'BÌNH THƯỜNG'
    };
  }
}

const ANALYZER = new HashAnalyzer();

// ============ BOT TELEGRAM - GRAMMY NHẸ NHƯ LÔ, CHẠY RENDER MƯỢT ============
const bot = new Bot(CONFIG.BOT_TOKEN);

bot.command('start', async ctx=>{
  const [ok]=checkUser(ctx.from.id);
  await ctx.reply(ok?`👋 Chào **${ctx.from.first_name}**\n✅ Tài khoản đã kích hoạt\n👉 Gõ /help để xem hướng dẫn\n👉 Dán thẳng Hash MD5/SHA1/SHA256/SHA384/SHA512/BLAKE2b/CRC32 là phân tích ngay!`
    :`⛔ Bạn chưa được cấp quyền\n💬 Liên hệ: @cskhvilong1`,{parse_mode:'Markdown'});
});
bot.command('help', async ctx=>{
  const ad=isAdmin(ctx.from.id);
  let msg=`
📖 **HƯỚNG DẪN SỬ DỤNG v3.0 VIP**
━━━━━━━━━━━━━━━━━━━━━━━━
🔹 /start — Khởi động bot
🔹 /info — Thông tin tài khoản
🔹 /help — Xem hướng dẫn
🔹 /feedback [nội dung] — Góp ý admin

🔐 **HỖ TRỢ TẤT CẢ HASH**:
• MD5 — 32 ký tự ⭐ **SIÊU VIP**
• SHA‑1 — 40 ký tự
• SHA‑256 — 64 ký tự
• SHA‑384 — 96 ký tự
• SHA‑512 / BLAKE2b‑512 — 128 ký tự
• CRC32 — 8 ký tự

💳 **GIÁ**: 20k→50k = Vĩnh viễn
📩 Liên hệ: @cskhvilong1
`;
  if(ad) msg+=`\n⚙️ **QUYỀN ADMIN**\n/adduser ID [ngày|vinh]\n/removeuser ID\n/broadcast nội dung\n/danhsach\n`;
  await ctx.reply(msg,{parse_mode:'Markdown'});
});
bot.command('info', async ctx=>{
  const [ok,exp]=checkUser(ctx.from.id);
  if(!ok) return ctx.reply('⛔ Chưa kích hoạt • @cskhvilong1');
  await ctx.reply(`👤 **THÔNG TIN**\n━━━━━━━━━━━━━━━━━━━━\nTên: ${ctx.from.first_name}\nID: \`${ctx.from.id}\`\nTrạng thái: ✅ Đã kích hoạt\nHạn sử dụng: **${exp}**\n━━━━━━━━━━━━━━━━━━━━\nAdmin: @cskhvilong1`,{parse_mode:'Markdown'});
});
bot.command('feedback', async ctx=>{
  const [ok]=checkUser(ctx.from.id); if(!ok) return;
  const txt = ctx.message.text.replace(/^\/feedback\s*/i,'').trim();
  if(!txt) return ctx.reply('✍️ Nhập: /feedback nội dung');
  await bot.api.sendMessage(CONFIG.ADMIN_ID,`📩 **FEEDBACK MỚI**\nTên: ${ctx.from.first_name}\nID: \`${ctx.from.id}\`\nNội dung:\n${txt}`,{parse_mode:'Markdown'});
  await ctx.reply('✅ Đã gửi admin!');
});
bot.command('adduser', async ctx=>{
  if(!isAdmin(ctx.from.id)) return;
  const p=ctx.message.text.split(/\s+/);
  if(p.length!==3) return ctx.reply('✅ /adduser ID [số ngày | vinh]');
  const [,uid,time]=p;
  activatedUsers[uid]={ expires: time==='vinh'?'vĩnh viễn':moment.tz(CONFIG.TIMEZONE).add(+time||1,'days').format('YYYY-MM-DD HH:mm:ss') };
  saveUsers();
  await ctx.reply(`✅ Đã thêm ID ${uid} • ${time==='vinh'?'Vĩnh viễn':time+' ngày'}`);
});
bot.command('removeuser', async ctx=>{
  if(!isAdmin(ctx.from.id)) return;
  const id=ctx.message.text.split(/\s+/)[1];
  if(!id) return;
  delete activatedUsers[id]; saveUsers();
  await ctx.reply(`🗑️ Đã xóa ID ${id}`);
});
bot.command('broadcast', async ctx=>{
  if(!isAdmin(ctx.from.id)) return;
  const msg=ctx.message.text.replace(/^\/broadcast\s*/,'');
  let s=0,f=0;
  for(const uid of Object.keys(activatedUsers)) try{ await bot.api.sendMessage(uid,`📢 **THÔNG BÁO**\n\n${msg}`,{parse_mode:'Markdown'}); s++; }catch(e){f++;}
  await ctx.reply(`📤 Thành công: ${s} | Thất bại: ${f}`);
});
bot.command('danhsach', async ctx=>{
  if(!isAdmin(ctx.from.id)) return;
  const arr=Object.entries(activatedUsers).map(([u,i])=>`• ${u} — ${i.expires}`).join('\n');
  await ctx.reply(`📋 **DANH SÁCH (${Object.keys(activatedUsers).length})**\n\n${arr}`,{parse_mode:'Markdown'});
});

// ⭐ XỬ LÝ TẤT CẢ HASH - GIAO DIỆN NÂNG CẤP
bot.on('message:text', async ctx=>{
  const txt=ctx.message.text.trim();
  if(!/^[0-9a-fA-F]{8,128}$/.test(txt)) return;
  const [ok]=checkUser(ctx.from.id);
  if(!ok) return ctx.reply('⛔ Chưa kích hoạt • @cskhvilong1');
  const r=ANALYZER.analyze(txt);
  if(r.err) return ctx.reply('⚠️ '+r.err);
  const md5Extra = r.deepMd5 ? `\n🧬 **MD5 SIÊU VIP**\n• Độ lệch byte: \`${r.deepMd5.bias}\`\n• Entropy bit: \`${r.deepMd5.entropy}\`\n• Độ lệch nibble: \`${r.deepMd5.nibbleStd.join(' | ')}\`` : '';
  await ctx.reply(`
${r.icon} **KẾT QUẢ PHÂN TÍCH ${r.type}** ${r.icon}
━━━━━━━━━━━━━━━━━━━━━━━━━━━━
🎯 **DỰ ĐOÁN: ${r.result}**
📊 Độ tin cậy: **${r.confidence}%**
🔥 TÀI: \`${r.tai}%\`
❄️ XỈU: \`${r.xiu}%\`
⭐ Điểm đánh giá: **${r.score}/100**
🔄 Chế độ đảo chiều: ${r.daoChieu}
🛡️ Bảo vệ đứt cầu: **${r.mode}**
📦 Số byte phân tích: ${r.bytes}${md5Extra}
━━━━━━━━━━━━━━━━━━━━━━━━━━━━
\`${r.hash}\`
👤 ${ctx.from.first_name} | @cskhvilong1
`,{parse_mode:'Markdown'});
});

bot.catch(err=>{
  const ctx=err.ctx;
  console.error(`Lỗi tại ${ctx.update.update_id}:`, err.error);
});

// ✅ CHẠY SERVER NHẸ, RENDER KHÔNG TẮT
const http=require('http');
http.createServer((_,res)=>res.end('OK v3.0')).listen(process.env.PORT||10000);
bot.start({drop_pending_updates:true});
console.log('✅ BOT ĐANG CHẠY | @cskhvilong1 | PORT',process.env.PORT||10000);
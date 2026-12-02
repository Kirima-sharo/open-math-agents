import OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments
import Mathlib
open _root_ renaming Nat→H,Fin→Z
open Option renaming some→Y
-- Uses lozeio notes 907590, 907592, 907593 and csjune R1 cd5137adb527f566af53f0f38a92c8bdf50ca0d7.
-- uses note #907590
-- uses note #907592
-- uses note #907593
open Bool renaming false_eq_true→SC
open Computability renaming Γ'→Tw
open Equiv renaming refl→Sq,symm_apply_apply→TG,sum_comp→UW,Perm→Vn
open False renaming elim→Ui
open Fin renaming elim0→Ta,update_cons_zero→Tk,ext→Ty,exists_succAbove_eq→Tz,lt_def→TB,cons_update→TT,cases→Uh,val→Uz,castLEEmb→Vd,ext_iff→Vs
open Finset renaming univ→Sz,mem_univ→SA,sum_add_distrib→SM,sum_le_sum→SQ,mem_filter→SY,sum_boole→Tl,range→Tu,card_le_card→TD,sum_sub_distrib→TH,card_le_card_of_injOn→Ud,sum_range_succ→Ug,card_equiv→Uj,card_union_le→Um,sum_congr→Up,card_sdiff_add_card_inter→UE,sum_comm→US,sum_filter→UY,Icc→Vo
open Fintype renaming card→Ts,sum_prod_type→TJ
open Function renaming update→Sb,iterate_succ_apply→Se,iterate_add_apply→Sf,update_of_ne→Ss,iterate_succ_apply'→SB,comp_def→SI,iterate_one→SO,update_eq_self→SP,Injective→TL,update_self→Un,comp_apply→Ut,update_idem→UQ
open Function.Embedding renaming inl→SR,refl→SZ
open Function.LeftInverse renaming injective→Tv
open Int renaming natAbs→Te
open List renaming replicate_succ→Sg,append_assoc→Sh,append_nil→Sj,length_cons→Sl,length_replicate→Sn,finRange→Sr,ofFn→St,length_append→Su,range→Sx,replicate_succ'→SE,map_cons→SG,replicate→SK,length_reverse→SL,reverse_reverse→SN,singleton_append→SV,drop_eq_getElem_cons→Tb,map_map→Td,length_map→Th,range_succ→Tj,ext_getElem→Tm,flatten_cons→To,reverse_append→Tp,sum_cons→Tr,length_ofFn→TI,take_append_drop→TK,mem_cons_of_mem→TM,map_append→TO,mem_finRange→TP,nodup_finRange→TW,flatMap_append→TY,cons_append→TZ,mem_cons_self→Ub,argmin_concat→Uc,map_ofFn→Uk,reverse_cons→Ul,pairwise_le_finRange→Uo,replicate_zero→Uu,take_append_getElem→Uw,nil_append→UA,reverseRecOn→UF,getElem_ofFn→UH,getElem_finRange→UJ,length_take→UK,map_singleton→UU,sum_ofFn→UZ,mem_ofFn→Va,range'→Vb,map_reverse→Ve,range'_succ→Vf,getElem_map→Vg,length_nil→Vi,map_nil→Vk,sum_append→Vm,length→Vr
open Matrix renaming vecCons→Ua
open Nat renaming zero_add→Si,add_comm→Sk,pos_of_ne_zero→Sm,mul_le_mul_right→So,compare_eq_ite_lt→Sy,mul_le_mul_left→SD,succ_mul→SF,add_assoc→SH,add_le_add→SJ,add_le_add_left→SU,compare_eq_lt→Tq,cast_nonneg→Tt,add_left_comm→TC,pow_le_pow_left→TE,add_le_add_right→TN,cast_add→TU,div_mul_le_self→TV,zero_le→TX,mul_comm→Ue,le_of_not_gt→Uq,succ_ne_zero→Ur,add_mul→Us,mul_assoc→Ux,add_lt_add_iff_left→UB,sub_add_cancel→UC,min_le_left→UD,add_sub_of_le→UG,zero_mul→UI,exists_eq_succ_of_ne_zero→UM,choose_two_right→UP,min_eq_left→UR,add_zero→UV,mul_le_mul→UX,cast_one→Vh,div_le_self→Vj,mod_add_div→Vl,one_mul→Vp,mul_one→Vq
open NeZero renaming ne→SS
open Num renaming to_of_nat→Vc
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments renaming cost→Sw
open Option renaming map_some→Ti,bind_some→Tn,getD_some→Tx
open Or renaming inr→Vt
open Polynomial renaming C→SW,eval_add→Tc,X→TA,eval_mul→TF,eval_C→TQ,eval_X→TR,eval_pow→Uv
open PosNum renaming cast_bit0→UN,cast_bit1→UO
open Prod renaming fst→Tf
open Prod.Lex renaming toLex_lt_toLex→Uy
open Real renaming sqrt→Sv,sqrt_nonneg→UL,sq_sqrt→UT
open StateTransition renaming EvalsToInTime→Sa
open StateTransition.EvalsToInTime renaming trans→Sp
open Sum renaming inr→Tg
open Turing.TM2 renaming step→Sc,stepAux→Sd,Stmt→SX,Cfg→Uf
abbrev H0:=List Tw
abbrev qZ1 (K:Type*):=K->H0
abbrev qZ2 (n:H):=Z n->Z n->Bool
abbrev qZ3 (n:H):=Vn (Z n)
abbrev qZ4 (n k:H):=List (Z n×Z k)
abbrev qZ5:=List H
abbrev qZ6:=Polynomial H
section
namespace kM
variable{V L A B:Type*}
lemma LO (c g f:L->ℚ) (e:ℚ) (b d:L)
  (h:∀ a,|f a - g a|≤e)
  (i:∀ a,c b+f b≤c a+f a):
  c b+g b<=c d+g d+2*e:=by
 have h₁:=(abs_le.mp (h b)).1
 have h₂:=(abs_le.mp (h d)).2
 linarith [i d]
def aT (f:A->ℚ):List A->ℚ
 | []=>0
 | x::xs=>f x+aT f xs
@[simp] lemma DB (f:A->ℚ) (xs ys:List A):
  aT f (xs++ys)=aT f xs+aT f ys:=by
 induction xs with
 | nil=>simp [aT]
 | cons x xs ih=>simp [aT,ih,add_assoc]
lemma yW (f g:A->ℚ) (a:List A):
  aT (fun x=>f x+g x) a=aT f a+aT g a:=by
 induction a with
 | nil=>simp [aT]
 | cons x a ih=>simp only [aT,ih];ac_rfl
lemma sP (g:B->ℚ) (f:A->B) (a:List A):
  aT g (a.map f)=aT (fun x=>g (f x)) a:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [aT,ih]
lemma PV (c:ℚ) (f:A->ℚ) (a:List A):
  aT (fun x=>c*f x) a=c*aT f a:=by
 induction a with
 | nil=>simp [aT]
 | cons x a ih=>simp [aT,ih,mul_add]
lemma PU (f g:A->ℚ) (a:List A) (h:∀ x∈a,f x≤g x):
  aT f a<=aT g a:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>
  exact add_le_add (h x Ub) (ih fun y hy=>h y (TM _ hy))
variable (g:A->A->ℚ)
def fe:List A->ℚ
 | []=>0
 | x::xs=>aT (g x) xs+fe xs
def iX (a b:List A):ℚ:=aT (fun x=>aT (g x) b) a
def k8 (a:List A) (x:A):ℚ:=aT (fun p=>g p x) a
lemma GZ (b c a:List A):
 iX g (b++c) a=iX g b a+iX g c a:=DB _ _ _
lemma G0 (a b:List A):
  iX g a b=aT (k8 g a) b:=by
 induction b with
 | nil=>
  induction a with
  | nil=>rfl
  | cons x a ih=>simpa [iX,aT] using ih
 | cons y b ih=>
  change aT (fun x=>g x y+aT (g x) b) a=k8 g a y+_
  rw [yW]
  exact congrArg (k8 g a y+·) ih
lemma Mk (a b:List A):
  fe g (a++b)=fe g a+fe g b+iX g a b:=by
 induction a with
 | nil=>simp [fe,iX,aT]
 | cons x a ih=>simp only [TZ,fe,DB,ih,iX,aT];ac_rfl
lemma Ck (p b f:List A):
  fe g (p++b++f)=fe g (p++f)+fe g b+
   aT (fun x=>k8 g p x+aT (g x) f) b:=by
 simp only [Mk,GZ,yW]
 rw [G0 g p b]
 unfold iX
 ac_rfl
lemma BH (c:∀ x y,0≤g x y∧g x y≤1) (a:List A):
  0<=fe g a∧fe g a<=(a.length.choose 2:ℚ):=by
 have b (x:A) (ys:List A):0<=aT (g x) ys∧aT (g x) ys<=ys.length:=by
  induction ys with
  | nil=>simp [aT]
  | cons y ys ih=>
   simp only [aT,Sl,TU,Vh]
   exact⟨add_nonneg (c x y).1 ih.1,by linarith [(c x y).2,ih.2]⟩
 induction a with
 | nil=>simp [fe]
 | cons x a ih=>
  simp only [fe,Sl,Nat.choose_succ_succ' _ 1,Nat.choose_one_right,
   TU]
  exact⟨add_nonneg (b x a).1 ih.1,add_le_add (b x a).2 ih.2⟩
def tag (a:V->L) (v:V):V×L:=(v,a v)
variable (dr:(V×L)->(V×L)->ℚ)
def DZ (p f:List (V×L)) (b:List V) (d:V->L)
  (c:V->L->ℚ) (e:V->ℚ):Prop:=
 ∀ v∈b,(∀ a,|c v a - aT (dr (v,a)) f|≤e v)∧
  ∀ a,k8 dr p (v,d v)+c v (d v)≤
   k8 dr p (v,a)+c v a
lemma NI (j:∀ x y,0≤dr x y∧dr x y≤1)
  (p f:List (V×L)) (b:List V) (d c:V->L)
  (i:V->L->ℚ) (e:V->ℚ) (h:DZ dr p f b d i e):
  fe dr (p++b.map (tag d)++f)<=
   fe dr (p++b.map (tag c)++f)+
   (2*aT e b+(b.length.choose 2:ℚ)):=by
 let g:=fun (x:V×L)=>k8 dr p x+aT (dr x) f
 have l (v) (hv:v∈b):g (tag d v)<=g (tag c v)+2*e v:=
  LO (fun a=>k8 dr p (v,a)) (fun a=>aT (dr (v,a)) f)
   (i v) (e v) (d v) (c v) (h v hv).1 (h v hv).2
 have k:=PU _ _ b l
 rw [yW (fun v=>g (tag c v)) (fun v=>2*e v),PV] at k
 have m:=(BH dr j (b.map (tag d))).2
 simp only [Th] at m
 have n:=(BH dr j (b.map (tag c))).1
 rw [Ck,Ck]
 change _+_+aT g (b.map (tag d))<=
  _+_+aT g (b.map (tag c))+_
 rw [sP,sP]
 linarith
def gF [LinearOrder V] [LinearOrder L] (a:V->V->Bool)
  (x y:V×L):ℚ:=
 if x.1=y.1 then 0 else
  if x.2<y.2∨(x.2=y.2∧x.1<y.1) then
   if a y.1 x.1 then 1 else 0
  else if a x.1 y.1 then 1 else 0
lemma PW [LinearOrder V] [LinearOrder L] (a:V->V->Bool)
  (x y:V×L):0<=gF a x y∧gF a x y<=1:=by
 unfold gF
 split_ifs<;>norm_num
lemma yX (q:A->ℚ) (a:List A):
  (∑ i:Z a.length,q (a.get i))=aT q a:=by
 induction a with
 | nil=>simp [aT]
 | cons x a ih=>simpa [Fin.sum_univ_succ,aT] using congrArg (q x+·) ih
section Sampling
open scoped BigOperators
variable [Fintype A] [Nonempty A]
lemma FA (f : A -> ℚ) (b : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (t : ℚ) :
    (𝔼 a, (f a - (𝔼 x, f x) + t)^2) <= 1 / 4 + t^2 := by
  let m := 𝔼 x, f x
  change (𝔼 a, (f a - m + t)^2) <= _
  have d : (𝔼 a, (f a - m + t)^2) =
      (𝔼 a, (f a)^2) + 2*(t-m)*m + (t-m)^2 := by
    calc
      _ = 𝔼 a, ((f a)^2 + 2*(t-m)*f a + (t-m)^2) :=
        Finset.expect_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [Finset.expect_add_distrib, <- Finset.mul_expect, Fintype.expect_const, m]
  have c : (𝔼 a, (f a)^2) <= m :=
    Finset.expect_le_expect fun a _ => by nlinarith [mul_nonneg (b a).1 (sub_nonneg.mpr (b a).2)]
  rw [d]
  nlinarith [sq_nonneg (m - 1/2)]
def jF (f:A->ℚ) (w:List A):=aT (fun a=>f a - (𝔼 x,f x)) w
lemma Ih{I:Type*}[Fintype I] (f:I->A->ℚ)
  (e:∀ i a,0≤f i a∧f i a≤1) (t:H) (g:0<t):
  ∃ w:List A,w.length=t^2∧
   ∑ i,|jF (f i) w|<=(Ts I:ℚ)*t/2:=by
 let Q (w:List A):=∑ i,(jF (f i) w)^2
 have c (n:H):∃ w,w.length=n∧Q w≤(Ts I:ℚ)*n/4:=by
  induction n with
  | zero=>exact⟨[],rfl,by simp [Q,jF,aT]⟩
  | succ n ih=>
   obtain⟨w,hw,hb⟩:=ih
   have j:(𝔼 a,Q (a::w))<=(Ts I:ℚ)/4+Q w:=by
    unfold Q
    rw [Finset.expect_sum_comm]
    calc _ <= ∑ i, (1/4 + (jF          (f i) w)^2) :=
      SQ                fun i _ => FA                (f i) (e i) _
     _=_:=by simp [SM];ring
   obtain⟨a,_,ha⟩:=Finset.exists_le_of_expect_le Finset.univ_nonempty j
   exact⟨a::w,by simp [hw],by push_cast;linarith⟩
 obtain⟨w,hw,hb⟩:=c (t^2)
 refine⟨w,hw,?_⟩
 have h (i:I):(t:ℚ)*|jF (f i) w|<=
   (jF (f i) w)^2+((t:ℚ)/2)^2:=by
  nlinarith [sq_nonneg (|jF (f i) w|-(t:ℚ)/2),sq_abs (jF (f i) w)]
 have b:=SQ (s:=Sz) (fun i _=>h i)
 simp only [<-Finset.mul_sum,SM,Finset.sum_const,Finset.card_univ,
  nsmul_eq_mul] at b
 unfold Q at hb
 push_cast at hb
 have d:(0:ℚ)<t:=by exact_mod_cast g
 by_contra! hbad
 nlinarith only [b,hb,mul_pos d (sub_pos.mpr hbad)]
omit [Nonempty A] in
lemma Fz (f:A->ℚ) (w:List A):
  jF f w=aT f w - (w.length:ℚ)*(𝔼 x,f x):=by
 induction w with
 | nil=>simp [jF,aT]
 | cons x w ih=>
  change f x - (𝔼 a,f a)+jF f w=_
  rw [ih]
  simp only [Sl,TU,Vh,aT]
  ring
lemma Ig [Fintype B] (f:B->A->ℚ)
  (g:∀ i a,0≤f i a∧f i a≤1) (t:H) (b:0<t):
  ∃ w:List A,w.length=t^2∧
   ∑ i,|((Ts A:ℚ)/(t:ℚ)^2)*aT (f i) w - ∑ a,f i a|<=(Ts B:ℚ)*Ts A/(2*t):=by
 obtain⟨w,hw,hbound⟩:=Ih f g t b
 refine⟨w,hw,?_⟩
 have ht':(0:ℚ)<t:=by exact_mod_cast b
 let c:=(Ts A:ℚ)/(t:ℚ)^2
 have d:0<=c:=div_nonneg (Tt _) (sq_nonneg _)
 have e (i:B):c*aT (f i) w - ∑ a,f i a=c*jF (f i) w:=by
  rw [Fz,hw,<-Fintype.card_mul_expect]
  push_cast
  dsimp [c]
  field_simp [ne_of_gt ht']
 change ∑ i,|c*aT (f i) w - ∑ a,f i a|<=_
 simp only [e,abs_mul,abs_of_nonneg d,<-Finset.mul_sum]
 calc
  _<=c*((Ts B:ℚ)*t/2):=mul_le_mul_of_nonneg_left hbound d
  _=_:=by
   dsimp [c]
   field_simp [ne_of_gt ht']
end Sampling
section SampledBlock
open scoped BigOperators
def lX (t:H) (p:List (V×L)) (n:H) (s:List (V×L)) (v:V) (a:L):ℚ:=
 k8 dr p (v,a)+((n:ℚ)/(t:ℚ)^2)*aT (dr (v,a)) s
def vl (t:H) (a:List V) (s:List (V×L)):Prop:=
 s.length=(if a.isEmpty then 0 else t^2)∧∀ x∈s,x.1∈a
variable (nb:List (V×L)->H->List (V×L)->V->L)
inductive qf (t:H):List (V×L)->List (List V)->List (V×L)->Prop
 | nil (p):qf t p [] []
 | cons{p b bs s tail}:
  vl t bs.flatten s->
  qf t (p++b.map (tag (nb p bs.flatten.length s))) bs tail->
  qf t p (b::bs) (b.map (tag (nb p bs.flatten.length s))++tail)
def bH (k t:H):List (List V)->ℚ
 | []=>0
 | b::bs=>(b.length:ℚ)*k*bs.flatten.length/t+(b.length.choose 2:ℚ)+
  bH k t bs
lemma D4 [Fintype L]
  (f:∀ x y,0≤dr x y∧dr x y≤1) (t:H) (h:0<t)
  (e:V->L) (b c:List V):
  ∃ s,vl t c s∧
   aT (fun v=>∑ a:L,|((c.length:ℚ)/(t:ℚ)^2)*aT (dr (v,a)) s -
    aT (dr (v,a)) (c.map (tag e))|) b<=
   (b.length:ℚ)*Ts L*c.length/(2*t):=by
 cases c with
 | nil=>exact⟨[],by simp [vl],by simp [aT,<-yX]⟩
  | cons x xs =>
    let c := x :: xs
    let j : Nonempty (Z c.length) := ⟨0⟩
    let d (i : Z c.length) := tag e (c.get i)
    obtain ⟨w, hw, he⟩ := Ig
      (fun (r : Z b.length × L) (i : Z c.length) => dr (b.get r.1, r.2) (d i))
      (fun r i => f _ _) t h
    refine ⟨w.map d, ⟨by simp [hw], ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact c.get_mem i
    · have g (z : V × L) : ∑ i, dr z (d i) = aT (dr z) (c.map (tag e)) := by
        rw [sP, <- yX]
      simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, TJ, g] at he
      rw [<- yX]
      simpa only [sP] using he
lemma IN [Fintype L] [Nonempty L]
  (h:∀ x y,0≤dr x y∧dr x y≤1) (t:H) (m:0<t)
  (j:∀ p n s v a,lX dr t p n s v (nb p n s v)≤lX dr t p n s v a)
  (e:V->L) (p:List (V×L)) (f:List (List V)):
  ∃ out,qf nb t p f out∧
   fe dr (p++out)<=fe dr (p++f.flatten.map (tag e))+
    bH (Ts L) t f:=by
 induction f generalizing p with
 | nil=>exact⟨[],.nil p,by simp [bH]⟩
 | cons b bs ih=>
  let d:=bs.flatten
  obtain⟨s,d8,he⟩:=D4 dr h t m e b d
  let g:=nb p d.length s
  let i (x:V×L):=((d.length:ℚ)/(t:ℚ)^2)*aT (dr x) s
  let c (x:V×L):=|i x - aT (dr x) (d.map (tag e))|
  have k:=NI dr h p (d.map (tag e)) b g e
   (fun v a=>i (v,a)) (fun v=>∑ a,c (v,a))
   (fun v _=>⟨fun a=>Finset.single_le_sum (fun l _=>show 0<=c (v,l) from abs_nonneg _)
    (SA a),j p d.length s v⟩)
  obtain⟨out,branch,bF⟩:=ih (p++b.map (tag g))
  refine⟨_,.cons d8 branch,?_⟩
  simp only [To,TO,<-Sh,bH]
  change aT (fun v=>∑ a,c (v,a)) b<=_ at he
  dsimp only [g,d] at k bF he ⊢
  linarith [show 2*((b.length:ℚ)*Ts L*bs.flatten.length/(2*t))=
   (b.length:ℚ)*Ts L*bs.flatten.length/t by ring]
end SampledBlock
end kM
end
section
namespace iN
variable{α:Type*}
def cP (b:α->H) (a:α) (c:List α):α:=
 (List.argmin b (a::c)).getD a
lemma Ew (c:α->H) (b:α) (d:List α):
  cP c b d∈List.argmin c (b::d):=by
 unfold cP
 cases h:List.argmin c (b::d) with
 | none=>simp only [List.argmin_eq_none] at h;cases h
 | some a=>simp
lemma zT (c:α->H) (b:α) (d:List α)
  {a:α}(e:a∈b::d):
  c (cP c b d)<=c a:=
 List.le_of_mem_argmin e (Ew c b d)
def pT (a:List α):(d:H)->List (Z d->α)
 | 0=>[Ta]
 | d+1=>(a×ˢ pT a d).map (fun p=>Fin.cons p.1 p.2)
lemma K1 (a:List α) (d:H):
  (pT a d).length=a.length^d:=by
 induction d with
 | zero=>simp [pT]
 | succ d ih=>simp [pT,List.length_product,ih,Nat.pow_succ,Ue]
end iN
end
section
namespace qm
open kM iN
variable{V A:Type*}{k:H}
def mS (f:A->ℚ) (a:A) (b:List A):A:=
 (b.argmin f).getD a
lemma KX (f:A->ℚ) (d:A){c:List A}{a:A}(e:a∈c):
  mS f d c∈c∧f (mS f d c)<=f a:=by
 have g:mS f d c∈c.argmin f:=by
  unfold mS
  cases h:c.argmin f with
  | none=>exact Ui (by simp [List.argmin_eq_none.mp h] at e)
  | some b=>simp
 exact⟨List.argmin_mem g,List.le_of_mem_argmin e g⟩
variable (dr:(V×Z k)->(V×Z k)->ℚ)
def k6 [NeZero k] (t:H) (p:List (V×Z k)) (n:H)
  (s:List (V×Z k)) (v:V):Z k:=
 mS (lX dr t p n s v) 0 (Sr k)
lemma IU [NeZero k] (t:H) (p:List (V×Z k)) (n:H)
  (s:List (V×Z k)) (v:V) (a:Z k):
  lX dr t p n s v (k6 dr t p n s v)<=lX dr t p n s v a:=
 (KX _ 0 (TP a)).2
def yw (k t:H) (a:List V):List (List (V×Z k)):=
 (pT (a×ˢ Sr k) (if a.isEmpty then 0 else t^2)).map St
abbrev zi (V:Type*) (k:H):=
 List (V×Z k)->H->List (V×Z k)->V->Z k
def AO (a:zi V k) (t:H) (p:List (V×Z k)):
  List (List V)->List (List (V×Z k))
 | []=>[[]]
 | b::bs=>(yw k t bs.flatten).flatMap fun s=>
   let c:=b.map (tag (a p bs.flatten.length s))
   (AO a t (p++c) bs).map (c++·)
def count (k t:H):List (List V)->H
 | []=>1
 | _::bs=>(yw k t bs.flatten).length*count k t bs
end qm
end
section
namespace dQ
open kM qm
variable{V L X:Type*}
def ft [LinearOrder V] [LinearOrder L] (a:V->V->Bool) (x y:V×L):H:=
 if x.1=y.1 then 0 else
  if x.2<y.2∨(x.2=y.2∧x.1<y.1) then
   if a y.1 x.1 then 1 else 0
  else if a x.1 y.1 then 1 else 0
lemma En [LinearOrder V] [LinearOrder L] (a:V->V->Bool) (x y:V×L):
  (ft a x y:ℚ)=gF a x y:=by
 unfold ft gF
 split_ifs<;>norm_num
lemma tg [LinearOrder V] [LinearOrder L] (a:V->V->Bool) (x y:V×L):
 ft a x y<=1:=by unfold ft;split_ifs<;>decide
def j4 (f:X->H):List X->H
 | []=>0
 | x::xs=>f x+j4 f xs
lemma Pl (f:X->H) (a:List X):
  (j4 f a:ℚ)=aT (fun x=>(f x:ℚ)) a:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [j4,aT,ih]
lemma va (f:X->H) (h:∀ x,f x≤1) (a:List X):
  j4 f a<=a.length:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>
  simpa [j4,Sk] using SJ (h x) ih
variable [LinearOrder V] [LinearOrder L] (adj:V->V->Bool)
def gB (p:List (V×L)) (x:V×L):H:=j4 (fun y=>ft adj y x) p
def kF (s:List (V×L)) (x:V×L):H:=j4 (ft adj x) s
def bq (t:H) (p:List (V×L)) (n:H) (s:List (V×L)) (v:V) (a:L):H:=
 t^2*gB adj p (v,a)+n*kF adj s (v,a)
lemma C3 (t:H) (b:0<t) (p:List (V×L)) (n:H)
  (s:List (V×L)) (v:V) (a:L):
  (bq adj t p n s v a:ℚ)=(t:ℚ)^2*lX (gF adj) t p n s v a:=by
 simp only [bq,gB,kF,TU,Nat.cast_mul,Nat.cast_pow,Pl,
  En,lX,k8]
 have ht':(t:ℚ)≠0:=by exact_mod_cast b.ne'
 field_simp [ht']
lemma Ou (t:H) (c:0<t) (p:List (V×L)) (n:H)
  (s:List (V×L)) (v:V) (a b:L):
  bq adj t p n s v a<=bq adj t p n s v b↔
   lX (gF adj) t p n s v a<=lX (gF adj) t p n s v b:=by
 calc
  _↔(bq adj t p n s v a:ℚ)<=(bq adj t p n s v b:ℚ):=Nat.cast_le.symm
  _↔_:=by
   rw [C3 adj t c,C3 adj t c]
   exact mul_le_mul_iff_right₀ (by positivity)
lemma C5 (t:H) (p:List (V×L)) (n:H)
  (s:List (V×L)) (v:V) (a:L):
  bq adj t p n s v a<=t^2*p.length+n*s.length:=
 SJ (SD _ (va _ (fun y=>tg adj y (v,a)) p))
  (SD _ (va _ (tg adj (v,a)) s))
lemma Og{α:Type*}(f:α->H) (g:α->ℚ)
  (h:∀ a b,f a<f b↔g a<g b) (c:List α):c.argmin f=c.argmin g:=by
 induction c using UF with
 | nil=>rfl
 | append_singleton c a ih=>
  rw [Uc,Uc,ih]
  cases c.argmin g with
  | none=>rfl
  | some x=>simp only [h]
variable{k:H}
def ia [NeZero k] (t:H) (p:List (V×Z k)) (n:H)
  (s:List (V×Z k)) (v:V):Z k:=
 ((Sr k).argmin (bq adj t p n s v)).getD 0
lemma IR [NeZero k] (t:H) (c:0<t) (p:List (V×Z k)) (n:H)
  (s:List (V×Z k)) (v:V):
  ia adj t p n s v=k6 (gF adj) t p n s v:=by
 unfold ia k6 mS
 apply congrArg (fun o:Option (Z k)=>o.getD 0)
 apply Og
 intro a b
 exact (not_le.symm.trans (not_congr (Ou adj t c p n s v b a))).trans not_le
end dQ
end
section
namespace oF
def bZ (a:ℚ):H:=⌈2/a⌉₊+1
def b8 (a:ℚ):H:=⌈2*(bZ a:ℚ)/a⌉₊+1
lemma oU (a:ℚ):0<bZ a:=by simp [bZ]
lemma CX (a:ℚ):0<b8 a:=by simp [b8]
lemma EO (a:ℚ) (b:0<a):
  2<=a*(bZ a:ℚ):=by
 have h:2/a<=(bZ a:ℚ):=by
  have c:=Nat.le_ceil (2/a)
  dsimp [bZ]
  push_cast
  linarith
 have:=(div_le_iff₀ b).mp h
 linarith
lemma Oj (a:ℚ) (b:0<a):
  2*(bZ a:ℚ)<=a*(b8 a:ℚ):=by
 have h:2*(bZ a:ℚ)/a<=(b8 a:ℚ):=by
  have c:=Nat.le_ceil (2*(bZ a:ℚ)/a)
  dsimp [b8]
  push_cast
  linarith
 have:=(div_le_iff₀ b).mp h
 linarith
lemma PS (a:ℚ) (b:0<a) (n:H):
  (n:ℚ)^2/(2*bZ a)+
   (bZ a:ℚ)*(n:ℚ)^2/(2*b8 a)+
   (n:ℚ)^2/(2*bZ a)<=a*(n:ℚ)^2:=by
 have g:(0:ℚ)<bZ a:=by exact_mod_cast oU a
 have h:(0:ℚ)<b8 a:=by exact_mod_cast CX a
 have e:(1:ℚ)/(2*bZ a)<=a/4:=by
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [EO a b]
 have f:(bZ a:ℚ)/(2*b8 a)<=a/4:=by
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [Oj a b]
 have c:=mul_le_mul_of_nonneg_right e (sq_nonneg (n:ℚ))
 have d:=mul_le_mul_of_nonneg_right f (sq_nonneg (n:ℚ))
 calc
  _=(1/(2*bZ a))*(n:ℚ)^2+
    ((bZ a:ℚ)/(2*b8 a))*(n:ℚ)^2+
    (1/(2*bZ a))*(n:ℚ)^2:=by ring
  _<=a/4*(n:ℚ)^2+a/4*(n:ℚ)^2+a/4*(n:ℚ)^2:=
   add_le_add (add_le_add c d) c
  _<=a*(n:ℚ)^2:=by nlinarith [sq_nonneg (n:ℚ)]
end oF
end
section
namespace ea
def cost{n:H}(a:qZ2 n) (b:qZ3 n):H:=
 ((Sz:Finset (Z n×Z n)).filter
  (fun e=>a e.1 e.2=true∧b e.2<b e.1)).card
def cK{n k:H}(a:Z n->Z k) (i:Z k):Finset (Z n):=
 Finset.univ.filter (fun v=>a v=i)
lemma Fr{n:H}(s:Finset (Z n))
  (b:qZ3 n):
  ((s×ˢ s).filter (fun e=>b e.2<b e.1)).card=s.card.choose 2:=by
 let a:=s.map b.toEmbedding
 let c:=(Equiv.prodComm (Z n) (Z n)).trans (b.prodCongr b)
 calc
  _=((a×ˢ a).filter (fun e=>e.1<e.2)).card:=by
   apply Uj c
   rintro⟨u,v⟩
   simp [a,c,and_comm]
  _=a.card.choose 2:=Finset.card_product_filter_lt
  _=s.card.choose 2:=by simp [a]
lemma GN{n k:H}(f:qZ2 n)
  (a d:qZ3 n) (b:Z n->Z k)
  (l:∀ u v,b u≠b v->
   (d v<d u↔a v<a u)):
  cost f d<=cost f a+∑ i,(cK b i).card.choose 2:=by
 classical
 let c (r:qZ3 n):=(Sz:Finset (Z n×Z n)).filter
  (fun e=>f e.1 e.2=true∧r e.2<r e.1)
 let g (i:Z k):=((cK b i)×ˢ (cK b i)).filter
  (fun e=>d e.2<d e.1)
 have j:c d⊆c a∪Finset.univ.biUnion g:=by
  rintro⟨u,v⟩xF
  obtain⟨harc,hlt⟩:=(Finset.mem_filter.mp xF).2
  by_cases h:b u=b v
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨b u,SA _,by simpa [g,cK,h] using hlt⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨SA _,harc,(l u v h).mp hlt⟩)
 change (c d).card<=(c a).card+_
 calc
  _<=(c a∪Finset.univ.biUnion g).card:=TD j
  _<=(c a).card+(Finset.univ.biUnion g).card:=Um _ _
  _<=(c a).card+∑ i,(g i).card:=
   SU Finset.card_biUnion_le _
  _=_:=by simp only [g,Fr]
lemma Pm{n k:H}(a:Z n->Z k):
  (∑ i,(cK a i).card)=n:=by
 simpa [cK] using
  Finset.sum_card_fiberwise_eq_card_filter Sz Sz a
lemma GO{n k:H}(e:0<k) (b:qZ2 n)
  (d c:qZ3 n) (a:Z n->Z k)
  (f:∀ u v,a u≠a v->
   (c v<c u↔d v<d u))
  (h:∀ i,(cK a i).card≤n/k+1):
  cost b c<=cost b d+n^2/(2*k):=by
 apply (GN b d c a f).trans
 apply SU
 apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) e)).2
 have g:(∑ i,(cK a i).card.choose 2)*2<=n*(n/k):=by
  calc
   _=∑ i,(cK a i).card.choose 2*2:=Finset.sum_mul ..
   _<=∑ i,(cK a i).card*(n/k):=by
    apply SQ
    intro i _
    rw [UP]
    exact (TV _ _).trans
     (SD _ (Nat.sub_le_of_le_add (h i)))
   _=n*(n/k):=by rw [<-Finset.sum_mul,Pm]
 calc
  (∑ i,(cK a i).card.choose 2)*(2*k)
    =((∑ i,(cK a i).card.choose 2)*2)*k:=(Ux ..).symm
  _<=(n*(n/k))*k:=So _ g
  _=n*(n/k*k):=Ux ..
  _<=n*n:=SD _ (TV n k)
  _=n^2:=(pow_two n).symm
end ea
namespace jw
variable{n k:H}
def xS (a:Z n->Z k):Z n ↪ Z k×ₗ Z n where
 toFun v:=toLex (a v,v)
 inj' _ _ h:=congrArg (fun p=>(ofLex p).2) h
private def dm (a:Z n->Z k):Finset (Z k×ₗ Z n):=
 Finset.univ.map (xS a)
lemma BO (a:Z n->Z k):(dm a).card=n:=by
 simp [dm]
def y0 (a:Z n->Z k):Z n ≃ ↥(dm a) where
 toFun v:=⟨xS a v,Finset.mem_map.mpr ⟨v,SA v,rfl⟩⟩
 invFun p:=(ofLex p.val).2
 left_inv _:=rfl
 right_inv p:=by
  obtain⟨v,_,hv⟩:=Finset.mem_map.mp p.property
  apply Subtype.ext
  change xS a (ofLex p.val).2=p.val
  rw [<-hv]
  rfl
def cZ (a:Z n->Z k):qZ3 n:=
 (y0 a).trans ((dm a).orderIsoOfFin (BO a)).symm.toEquiv
lemma uK (a:Z n->Z k) (u v:Z n):
  cZ a u<cZ a v↔
   a u<a v∨a u=a v∧u<v:=by
 let e:=((dm a).orderIsoOfFin (BO a)).symm
 change e (y0 a u)<e (y0 a v)↔_
 exact e.lt_iff_lt.trans Uy
lemma Ng (a:Z n->Z k){u v:Z n}
  (h:a u≠a v):cZ a u<cZ a v↔a u<a v:=by
 simp [uK,h]
lemma Nd (a:qZ3 n) (b:Z n->Z k)
  (c:Monotone b){u v:Z n}(h:b (a u)≠b (a v)):
  cZ (b∘a) u<cZ (b∘a) v↔a u<a v:=by
 rw [Ng (b∘a) (u:=u) (v:=v) h]
 exact⟨fun hlt=>lt_of_not_ge (fun hge=>hlt.not_ge (c hge)),
  fun hlt=>lt_of_le_of_ne (c hlt.le) h⟩
def eO (a:0<k) (p:Z n):Z k:=
 ⟨k*p.val/n,(Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt p.isLt)).mpr
  (Nat.mul_lt_mul_of_pos_left p.isLt a)⟩
lemma Cq (a:0<k):Monotone (eO (n:=n) a):=
 fun _ _ h=>Nat.div_le_div_right (SD _ h)
lemma Nh (a:qZ3 n) (b:0<k){u v:Z n}
  (h:eO b (a u)≠eO b (a v)):
  cZ (eO b∘a) u<cZ (eO b∘a) v↔a u<a v:=
 Nd a _ (Cq b) h
lemma MH (a:0<k){p q:Z n}(b:p<=q)
  (h:eO a p=eO a q):q.val - p.val<=n/k:=by
 have e:k*p.val/n=k*q.val/n:=congrArg Uz h
 have c:=Nat.zero_lt_of_lt p.isLt
 have g:k*q.val<k*p.val+n:=calc
  k*q.val<(k*q.val/n+1)*n:=
   (Nat.div_lt_iff_lt_mul c).mp (Nat.lt_succ_self _)
  _=k*p.val/n*n+n:=by rw [<-e,Nat.add_one_mul]
  _<=k*p.val+n:=TN (TV _ _) _
 have f:k*p.val+k*(q.val - p.val)=k*q.val:=by
  rw [<-Nat.mul_add,UG b]
 have d:k*(q.val - p.val)<n:=by omega
 exact (Nat.le_div_iff_mul_le a).mpr ((Ue _ _).trans_le d.le)
lemma z2 (b:qZ3 n) (c:0<k) (i:Z k):
  (Finset.univ.filter (fun v=>eO c (b v)=i)).card<=n/k+1:=by
  let s := Finset.univ.filter (fun v => eO c (b v) = i)
  change s.card <= n / k + 1
  obtain hempty | hs := s.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨a, ha, g5⟩ := s.exists_min_image (fun v => (b v).val) hs
  let d := fun v => (b v).val - (b a).val
  rw [<- Finset.card_range (n / k + 1)]
  apply Ud d
  · intro v hv
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact MH c (g5 v hv)
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu v hv heq
    have e := g5 u hu
    have f := g5 v hv
    apply b.injective
    apply Ty
    change (b u).val - (b a).val = (b v).val - (b a).val at heq
    omega
end jw
namespace zm
open ea jw
def CP{n k:H}(b:qZ3 n) (a:0<k):qZ3 n:=
 cZ (eO a∘b)
lemma GS{n k:H}(a:qZ2 n)
  (b:qZ3 n) (c:0<k):
  cost a (CP b c)<=cost a b+n^2/(2*k):=by
  apply GO c a b _ (eO c ∘ b)
  · intro u v h
    exact Nh b c (Ne.symm h)
  · exact z2 b c
lemma GU{n k:H}(a:qZ2 n)
  (b:qZ3 n) (c:0<k):
  (cost a (CP b c):ℚ)<=(cost a b:ℚ)+(n:ℚ)^2/(2*k):=by
 calc
  _<=((cost a b+n^2/(2*k):H):ℚ):=
   Nat.cast_le.mpr (GS a b c)
  _<=_:=by
   rw [TU]
   apply add_le_add_right
   simpa only [pow_two,Nat.cast_mul,Nat.cast_ofNat] using
    (Nat.cast_div_le (α:=ℚ) (m:=n*n) (n:=2*k))
end zm
end
section
namespace zl
open kM
variable{V:Type*}
def eV:List (List V)->H
 | []=>0
 | b::bs=>b.length.choose 2+eV bs
def mF:List (List V)->ℚ
 | []=>0
 | b::bs=>(b.length:ℚ)*bs.flatten.length+mF bs
lemma Mp (a:List (List V)) (q:H)
  (h:∀ b∈a,b.length≤q+1):
  eV a*2<=a.flatten.length*q:=by
 induction a with
 | nil=>simp [eV]
 | cons b bs ih=>
  have c:b.length.choose 2*2<=b.length*q:=by
   rw [UP]
   exact (TV _ _).trans
    (SD _ (Nat.sub_le_of_le_add (h b Ub)))
  have d:=ih (fun x hx=>h x (TM _ hx))
  simp only [eV,To,Su]
  nlinarith
lemma Eu (a:List (List V)){r:H}(f:0<r)
  (h:∀ b∈a,b.length≤a.flatten.length/r+1):
  (eV a:ℚ)<=(a.flatten.length:ℚ)^2/(2*r):=by
 have d:=Mp a (a.flatten.length/r) h
 have e:=TV a.flatten.length r
 have c:eV a*2*r<=a.flatten.length^2:=by
  have g:=So r d
  have i:=SD a.flatten.length e
  nlinarith
 apply (le_div_iff₀ (by positivity:(0:ℚ)<2*r)).2
 exact_mod_cast (by simpa only [Ux] using c:
  eV a*(2*r)<=a.flatten.length^2)
lemma GY (a:List (List V)):
  2*mF a<=(a.flatten.length:ℚ)^2:=by
 induction a with
 | nil=>simp [mF]
 | cons b bs ih=>
  simp only [mF,To,Su,TU]
  nlinarith [sq_nonneg (b.length:ℚ)]
lemma wy (k t:H) (a:List (List V)):
  bH k t a=(k:ℚ)/t*mF a+eV a:=by
 induction a with
 | nil=>simp [bH,mF,eV]
 | cons b bs ih=>
  simp only [bH,mF,eV,TU,ih]
  ring
lemma EP (k t:H) (a:List (List V)){r:H}(c:0<r)
  (h:∀ b∈a,b.length≤a.flatten.length/r+1):
  bH k t a<=
   (k:ℚ)*(a.flatten.length:ℚ)^2/(2*t)+
   (a.flatten.length:ℚ)^2/(2*r):=by
 rw [wy]
 have e:mF a<=(a.flatten.length:ℚ)^2/2:=by
  linarith [GY a]
 have f:=mul_le_mul_of_nonneg_left e
  (div_nonneg (Tt k) (Tt t))
 have d:=Eu a c h
 calc
  _<=(k:ℚ)/t*((a.flatten.length:ℚ)^2/2)+
    (a.flatten.length:ℚ)^2/(2*r):=add_le_add f d
  _=_:=by ring
end zl
end
section
namespace f7
open jw
def cR (n:H){r:H}(a:0<r) (i:Z r):List (Z n):=
 (Sr n).filter (fun v=>eO a v=i)
def bL (n:H){r:H}(a:0<r):List (List (Z n)):=
 (Sr r).map (cR n a)
lemma pF{n r:H}(a:0<r) (i:Z r) (v:Z n):
  v∈cR n a i↔eO a v=i:=by
 simp [cR,TP]
lemma tq (n:H){r:H}(a:0<r):(bL n a).length=r:=by
 simp [bL]
lemma mem_flatten{n r:H}(a:0<r) (v:Z n):v∈(bL n a).flatten:=by
 let i:=eO a v
 exact List.mem_flatten.mpr ⟨cR n a i,
  List.mem_map.mpr ⟨i,TP i,rfl⟩,(pF a i v).mpr rfl⟩
lemma A3 (n:H){r:H}(a:0<r):
    (bL n a).flatten.Pairwise (· < ·) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact (List.pairwise_lt_finRange n).filter _
  · apply List.pairwise_map.mpr
    apply (List.pairwise_lt_finRange r).imp
    intro i j hij u hu v hv
    have h : eO a u < eO a v := by
      simpa only [(pF a i u).mp hu, (pF a j v).mp hv] using hij
    exact lt_of_not_ge (fun hge => h.not_ge (Cq a hge))
lemma A2 (n:H){r:H}(a:0<r):(bL n a).flatten.Nodup:=
 (A3 n a).imp (fun h=>ne_of_lt h)
lemma xe (n:H){r:H}(a:0<r):
  (bL n a).flatten=Sr n:=by
 apply List.Perm.eq_of_pairwise' ((A3 n a).imp (fun h=>le_of_lt h))
  (Uo n)
 apply (List.perm_ext_iff_of_nodup (A2 n a) (TW n)).mpr
 exact fun v=>⟨fun _=>TP v,fun _=>mem_flatten a v⟩
lemma xf (n:H){r:H}(a:0<r):(bL n a).flatten.length=n:=by
 simp [xe]
lemma EB (n:H){r:H}(a:0<r) (i:Z r):
  (cR n a i).length<=n/r+1:=by
 have b:(cR n a i).Nodup:=(TW n).filter _
 have c:(cR n a i).toFinset=Finset.univ.filter (fun v=>eO a v=i):=by
  ext v
  simp [pF]
 rw [<-List.toFinset_card_of_nodup b,c]
 exact z2 (Sq (Z n)) a i
lemma K0{n r:H}(a:0<r){b:List (Z n)}
  (c:b∈bL n a):b.length<=n/r+1:=by
 obtain⟨i,_,rfl⟩:=List.mem_map.mp c
 exact EB n a i
lemma lG (n k t:H){r:H}(a:0<r):
  kM.bH k t (bL n a)<=
   (k:ℚ)*(n:ℚ)^2/(2*t)+(n:ℚ)^2/(2*r):=by
 have h:=zl.EP k t (bL n a) a
  (fun _ hb=>by simpa only [xf] using K0 a hb)
 simpa only [xf] using h
end f7
end
section
namespace v5
open kM ea jw
lemma PR{V:Type*}[DecidableEq V] (f:V->ℚ) (a:List V)
  (b:a.Nodup):aT f a=∑ v∈a.toFinset,f v:=by
 induction a with
 | nil=>simp [aT]
 | cons v a ih=>
  obtain⟨hnot,nP⟩:=List.nodup_cons.mp b
  simp [aT,hnot,ih nP]
lemma Ml{V A:Type*}[DecidableEq V] (g:A->A->ℚ) (c:V->A)
  (b:V->V->ℚ) (h:∀ v,b v v=0)
  (d:∀ u v,g (c u) (c v)=b u v+b v u)
  (a:List V) (e:a.Nodup):
  fe g (a.map c)=∑ u∈a.toFinset,∑ v∈a.toFinset,b u v:=by
 induction a with
 | nil=>simp [fe]
 | cons x a ih=>
  obtain⟨hnot,nP⟩:=List.nodup_cons.mp e
  have f:x∉a.toFinset:=by simpa using hnot
  simp only [SG,fe,sP,PR _ _ nP,ih nP,
   List.toFinset_cons,Finset.sum_insert f,h,zero_add,d,SM]
  ac_rfl
def hO{n:H}(a:qZ2 n) (r:qZ3 n)
 (u v:Z n):ℚ:=if a u v=true∧r v<r u then 1 else 0
lemma O9{n k:H}(a:qZ2 n)
  (b:Z n->Z k) (u v:Z n):
  gF a (tag b u) (tag b v)=
      hO a (cZ b) u v + hO a (cZ b) v u := by
  by_cases c : u = v
  · subst v
    simp [gF, tag, hO]
  · by_cases h : cZ b u < cZ b v
    · have d := (uK b u v).mp h
      cases ha : a v u <;> simp [gF, tag, hO, c, d, h, not_lt_of_ge h.le, ha]
    · have e : cZ b v < cZ b u :=
        lt_of_le_of_ne (le_of_not_gt h) (fun heq => c ((cZ b).injective heq.symm))
      have d := mt (uK b u v).mpr h
      cases ha : a u v <;> simp [gF, tag, hO, c, d, h, e, ha]
lemma Cj{n k:H}(a:qZ2 n)
  (c:Z n->Z k) (b:List (Z n)) (d:b.Nodup)
  (e:∀ v,v∈b):
  fe (gF a) (b.map (tag c))=(cost a (cZ c):ℚ):=by
 have f:b.toFinset=Sz:=Finset.eq_univ_of_forall (fun v=>by simpa using e v)
 rw [Ml (gF a) (tag c) (hO a (cZ c))
  (fun v=>by simp [hO]) (O9 a c) b d,f]
 unfold cost
 rw [Finset.natCast_card_filter,TJ]
 rfl
end v5
end
section
namespace ni
open kM qm jw
variable{V:Type*}{n k:H}
def f3 [DecidableEq V] [NeZero k]:List (V×Z k)->V->Z k
 | [],_=>0
 | x::xs,v=>if v=x.1 then x.2 else f3 xs v
lemma KR [DecidableEq V] [NeZero k] (b:List (V×Z k))
  (c:(b.map Tf).Nodup){x:V×Z k}(a:x∈b):
  f3 b x.1=x.2:=by
 induction b with
 | nil=>simp at a
 | cons y ys ih=>
    obtain ⟨hnot, nP⟩ := List.nodup_cons.mp c
    rcases List.mem_cons.mp a with rfl | a
    · simp [f3]
    · have hne : x.1 ≠ y.1 := fun heq => hnot (heq ▸ List.mem_map_of_mem a)
      simpa [f3, hne] using ih nP a
lemma Dw [DecidableEq V] [NeZero k] (a:List (V×Z k))
  (b:(a.map Tf).Nodup):(a.map Tf).map (tag (f3 a))=a:=by
 calc
  _=a.map id:=by
   rw [Td]
   exact List.map_congr_left fun x hx=>Prod.ext rfl (KR a b hx)
  _=a:=List.map_id a
variable (adj:qZ2 n)
end ni
end
section
namespace e7
open kM qm iN
open ni jw dQ
variable{n k:H}
abbrev cF (n k:H):=qZ4 n k
variable [NeZero k] (adj:qZ2 n)
def bA (t:H) (p:cF n k) (w:cF n k):List (List (Z n))->cF n k
 | []=>[]
 | b::bs=>
  let a:=b.map (tag (ia adj t p bs.flatten.length (w.take (t^2))))
  a++bA t (p++a) (w.drop (t^2)) bs
lemma AJ (t:H) (p w:cF n k) (a:List (List (Z n))):
  (bA adj t p w a).map Tf=a.flatten:=by
 induction a generalizing p w with
 | nil=>rfl
 | cons b a ih=>simp [bA,Td,SI,tag,ih]
lemma HC (t:H) (p s s':cF n k):
  ia adj t p 0 s=ia adj t p 0 s':=by
 funext v
 have b:bq adj t p 0 s v=bq adj t p 0 s' v:=funext (fun a=>by simp [bq])
 simp only [ia,b]
lemma Nt (v₀:Z n) (t:H){p e:cF n k}{a:List (List (Z n))}
  (h:qf (ia adj t) t p a e):
  ∃ w:cF n k,w.length=a.length*t^2∧bA adj t p w a=e:=by
 induction h with
 | nil=>exact⟨[],by simp,rfl⟩
  | @cons p b a s tail d8 branch ih =>
    obtain ⟨cB, lenrest, hrest⟩ := ih
    let x : cF n k := if a.flatten.isEmpty then SK (t^2) (v₀, 0) else s
    have f : x.length = t^2 := by
      unfold x
      split <;> rename_i h
      · simp
      · simpa [vl, h] using d8.1
    have i : ia adj t p a.flatten.length x = ia adj t p a.flatten.length s := by
      by_cases g : a.flatten = []
      · rw [g, Vi]
        exact HC _ _ _ _ _
      · simp [x, List.isEmpty_iff, g]
    refine ⟨x ++ cB, ?_, ?_⟩
    · simp [f, lenrest, Us, Sk]
    · have d : (x ++ cB).take (t^2) = x := f ▸ List.take_left
      have c : (x ++ cB).drop (t^2) = cB := f ▸ List.drop_left
      simp only [bA, d, c, i, hrest]
def b2 (t:H) (a:List (List (Z n))) (w:cF n k):qZ3 n:=
 cZ (f3 (bA adj t [] w a))
lemma Fl (t:H) (a:List (List (Z n))) (w:cF n k)
  (e:a.flatten.Nodup) (g:∀ v,v∈a.flatten):
  fe (gF adj) (bA adj t [] w a)=
   (ea.cost adj (b2 adj t a w):ℚ):=by
 let b:=bA adj t [] w a
 have d:b.map Tf=a.flatten:=AJ _ _ _ _ _
 have c:(b.map Tf).Nodup:=d ▸ e
 have f:a.flatten.map (tag (f3 b))=b:=d ▸ Dw b c
 change fe _ b=_
 rw [<-f,v5.Cj _ _ _ e g]
 rfl
lemma Hn (t:H) (r:0<t) (c:List (List (Z n)))
  (h:c.flatten.Nodup) (i:∀ v,v∈c.flatten) (l j:qZ3 n)
  (m:∀ w:cF n k,w.length=c.length*t^2->
   ea.cost adj l<=ea.cost adj (b2 adj t c w)):
    (ea.cost adj l : ℚ) <=
      ea.cost adj j + (n : ℚ)^2 / (2*k) + bH k t c := by
  by_cases d : n = 0
  · subst n
    simp only [ea.cost, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, zero_pow (by decide : (2:H) ≠ 0), zero_div, zero_add]
    clear h i m
    induction c with
  | nil=>simp [bH]
  | cons b c ih=>
   have g:b=[]:=List.eq_nil_iff_forall_not_mem.mpr fun v _=>Ta v
   simpa [bH,g] using ih
  · let q := Sm (SS k)
    let e := eO q ∘ j
    have u p f s v a :=
      IU (gF adj (L := Z k)) t p f s v a
    have o p f s v a := u p f s v a
    simp_rw [<- IR adj t r] at o
    obtain ⟨out, hbranch, hc⟩ := IN (gF adj) (ia adj t)
      (PW adj) t r o e [] c
    obtain ⟨w,hw,ho⟩ := Nt adj ⟨0, Sm d⟩ t hbranch
    simp only [UA, Fintype.card_fin] at hc
    rw [<- ho, Fl adj t c w h i,
      v5.Cj _ _ _ h i] at hc
    have g := zm.GU adj j q
    change (ea.cost adj (cZ e) : ℚ) <= _ at g
    have x : (ea.cost adj l : ℚ) <=
      ea.cost adj (b2 adj t c w) := by exact_mod_cast m w hw
    linarith
open oF f7
end e7
end
section
namespace b3
open Computability Turing
lemma KG{A B:Type*}(f:A->A) (g:B->B) (c:A->B)
  (a:A) (n:H)
  (b:∀ i<n,g (c (f^[i] a))=c (f (f^[i] a))):
  g^[n] (c a)=c (f^[n] a):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [SB,SB]
  rw [ih (fun i hi=>b i (Nat.lt_succ_of_lt hi)),b n n.lt_succ_self]
abbrev next{A:Type*}(b:A->Option A) (a:Option A):=a.bind b
def yV{A B:Type*}(f:A->Option A) (g:B->Option B) (d:A->B)
  {a:A}{b:Option A}{m:H}(c:Sa f a b m)
  (e:∀ i<c.steps,∀ x,(next f)^[i] (Y a)=Y x->
   g (d x)=(f x).map d):
  Sa g (d a) (b.map d) m where
 steps:=c.steps
 steps_le_m:=c.steps_le_m
 evals_in_steps:=by
  change (next g)^[c.steps] (Y (d a))=b.map d
  have h:=KG (next f) (next g) (Option.map d) (Y a) c.steps
   (fun i hi=>by
    cases hx:(next f)^[i] (Y a) with
    | none=>rfl
    | some x=>exact e i hi x hx)
  exact h.trans (congrArg (Option.map d) c.evals_in_steps)
section iM
abbrev aQ:=Tw
abbrev ay (K a:Type*):=SX (fun _:K=>aQ) a (Option aQ)
variable{K ak:Type*}[DecidableEq K]
private def mQ:Option aQ->Bool
 | some (.bit _)=>true
 | _=>false
def oh (aY acc:K) (aF cq bad:ak):ay K ak:=
 .pop aY (fun _ symbol=>symbol)
  (.branch mQ
   (.push acc (fun s=>s.getD .blank) (.load (fun _=>none) (.goto (fun _=>aF))))
   (.branch (fun s=>decide (s=Y .comma))
    (.load (fun _=>none) (.goto (fun _=>cq)))
    (.load (fun _=>none) (.goto (fun _=>bad)))))
def bI (a:qZ1 K) (aY acc:K) (b c:H0) (k:K):
 H0:=if k=aY then b else if k=acc then c else a k
variable (aj:ak->ay K ak) (base:qZ1 K)
variable{aY acc:K}{aF cq bad:ak}(hne:aY≠acc)
variable (aH:aj aF=oh aY acc aF cq bad)
end iM
end b3
end
section
namespace a7
open Computability Turing
abbrev aQ:=Tw
abbrev aL:aQ:=.bit true
def af (n:H):H0:=SK n aL
abbrev ay (K a:Type):=SX (fun _:K=>aQ) a Bool
def an{K a:Type}(l:a):ay K a:=.load (fun _=>false) (.goto (fun _=>l))
def ph{K b:Type}(e a:K) (d c:b):ay K b:=
 .pop e (fun _ x=>x.isSome) (.branch id
  (.push a (fun _=>aL) (.push a (fun _=>aL) (an d)))
  (an c))
def de{K c:Type}(e a:K) (f d:c) (b:Bool):ay K c:=
 .pop a (fun _ x=>x.isSome) (.branch id
  (.push e (fun _=>aL) (an f))
  (if b then .push e (fun _=>aL) (an d) else an d))
abbrev ah (m:H):=Option (Option (Z m))
def d6{m:H}(c a:H0) (b:qZ1 (Z m)):
  qZ1 (ah m)
 | none=>c
 | some none=>a
 | some (some i)=>b i
@[simp] private lemma Rx{m}(c a:H0) (aU:qZ1 (Z m)):
 d6 c a aU none=c:=rfl
@[simp] private lemma Rw{m}(c a:H0) (aU:qZ1 (Z m)):
 d6 c a aU (Y none)=a:=rfl
@[simp] private lemma RY{m}(c a x:H0) (aU:qZ1 (Z m)):
  Sb (d6 c a aU) none x=d6 x a aU:=by
 funext i
 rcases i with _ | (_ | i)<;>rfl
@[simp] private lemma RX{m}(c a x:H0) (aU:qZ1 (Z m)):
  Sb (d6 c a aU) (Y none) x=d6 c x aU:=by
 funext i
 rcases i with _ | (_ | i)<;>rfl
variable{m:H}
def fU{b:Type}(l:b) (c a:H0) (d:qZ1 (Z m)):
 Uf (fun _:ah m=>aQ) b Bool:=⟨Y l,false,d6 c a d⟩
abbrev gf{a:Type}(M:a->ay (ah m) a)
 (q:Option (Uf (fun _:ah m=>aQ) a Bool)):=q.bind (Sc M)
lemma Am{T:Type}(f:T->T) (q:H->H->T) (d:H)
  (h:∀ n a,f (q (n+1) a)=q n (a+d)) (n a:H):
  f^[n] (q n a)=q 0 (a+n*d):=by
 induction n generalizing a with
 | zero=>simp
 | succ n ih=>
  rw [Se,h,ih]
  simp only [Us,Vp]
  ac_rfl
lemma Fb{i:Type}(M:i->ay (ah m) i)
  (h g f:i) (b:Bool)
  (k:M h=ph none (Y none) h g)
  (j:M g=de none (Y none) g f b)
  (n:H) (e:qZ1 (Z m)):
  (gf M)^[3*n+2] (Y (fU h (af n) [] e))=
   Y (fU f (af (2*n+b.toNat)) [] e):=by
 let d:=fun c a=>Y (fU h (af c) (af a) e)
 let r:=fun a c=>Y (fU g (af c) (af a) e)
 have o (c a:H):gf M (d (c+1) a)=d c (a+2):=by
  simp [d,gf,fU,Sc,k,ph,an,Sd,
   af,Sg]
 have p (a:H):gf M (d 0 a)=r a 0:=by
  simp [d,r,gf,fU,Sc,k,ph,an,Sd,af]
 have l (a c:H):gf M (r (a+1) c)=r a (c+1):=by
  simp [r,gf,fU,Sc,j,de,an,Sd,
   af,Sg]
 have q (c:H):gf M (r 0 c)=Y (fU f (af (c+b.toNat)) [] e):=by
  cases b<;>simp [r,gf,fU,Sc,j,de,an,
   Sd,af,Sg]
 have h₁:(gf M)^[n+1] (d n 0)=r (2*n) 0:=by
  rw [SB,Am _ d 2 o n 0,Si,Ue n 2,p]
 have h₂:(gf M)^[2*n+1] (r (2*n) 0)=
   Y (fU f (af (2*n+b.toNat)) [] e):=by
  rw [SB,Am _ r 1 l (2*n) 0,Si,Vq,q]
 change (gf M)^[3*n+2] (d n 0)=_
 rw [show 3*n+2=(2*n+1)+(n+1) by omega,Sf,h₁,h₂]
end a7
end
section
namespace cy
open Computability Turing
open b3 (bI)
open a7 (aQ ay an af aL)
abbrev sS (K a:Type):=Uf (fun _:K=>aQ) a Bool
abbrev next:=@b3.next
variable{K ak:Type}[DecidableEq K]
def aG (l:ak) (a:qZ1 K) (aY acc:K) (b c:H0):
 sS K ak:=⟨Y l,false,bI a aY acc b c⟩
private def mQ:Option aQ->Bool
 | some (.bit _)=>true
 | _=>false
private def kS:Option aQ->Bool
 | some (.bit b)=>b
 | _=>false
def oh (aY acc:K) (aF cq bad:ak):ay K ak:=
 .peek aY (fun _ s=>mQ s) (.branch id
  (.pop aY (fun _ s=>kS s) (.push acc .bit (an aF)))
  (.pop aY (fun _ s=>decide (s=Y .comma)) (.branch id (an cq) (an bad))))
def bB (source a8:K) (cd cq:ak):ay K ak:=
 a7.de a8 source cd cq false
@[simp] lemma pv (base:qZ1 K) (aY acc:K) (xs ys:H0):
 bI base aY acc xs ys aY=xs:=by simp [bI]
lemma gM (a:qZ1 K){aY acc:K}(hne:aY≠acc) (c b:H0):
 bI a aY acc c b acc=b:=by simp [bI,hne.symm]
lemma fK (a:qZ1 K) (aY acc:K) (d b c:H0):
  Sb (bI a aY acc d b) aY c=bI a aY acc c b:=by
 funext k
 by_cases h:k=aY<;>simp [bI,Sb,h]
lemma gz (a:qZ1 K){aY acc:K}(hne:aY≠acc)
  (c e b:H0):
  Sb (bI a aY acc c e) acc b=bI a aY acc c b:=by
  funext k
  by_cases d : k = acc
  · subst k
    simp [bI, hne.symm]
  · simp [bI, Sb, d]
variable (aj:ak->ay K ak) (base:qZ1 K)
variable{aY acc:K}{aF cq bad:ak}(hne:aY≠acc)
variable (aH:aj aF=oh aY acc aF cq bad)
include hne aH in
lemma yN (b:Bool) (a c:H0):
  Sc aj (aG aF base aY acc (.bit b::a) c)=
   Y (aG aF base aY acc a (.bit b::c)):=by
 simp [aG,Sc,aH,oh,an,Sd,mQ,kS,
  fK,gM base hne,gz base hne]
include aH in
lemma Pe (a b:H0):
  Sc aj (aG aF base aY acc (.comma::a) b)=
   Y (aG cq base aY acc a b):=by
 simp [aG,Sc,aH,oh,Sd,mQ,an,fK]
include hne aH in
lemma H9 (a:List Bool) (d c:H0):
  (next (Sc aj))^[a.length]
   (Y (aG aF base aY acc (a.map .bit++d) c))=
   Y (aG aF base aY acc d ((a.map .bit).reverse++c)):=by
 induction a generalizing c with
 | nil=>rfl
 | cons b bs ih=>
  rw [Sl,Se]
  change (next (Sc aj))^[bs.length]
   (Sc aj (aG aF base aY acc (.bit b::(bs.map .bit++d)) c))=_
  rw [yN aj base hne aH,ih]
  simp
include hne aH in
lemma H8 (a:List Bool) (b c:H0):
  (next (Sc aj))^[a.length+1]
   (Y (aG aF base aY acc (a.map .bit++.comma::b) c))=
   Y (aG cq base aY acc b ((a.map .bit).reverse++c)):=by
 rw [SB,H9 aj base hne aH]
 exact Pe aj base aH _ _
variable{source a8:K}{cd bT:ak}(hd:source≠a8)
variable (nZ:aj cd=bB source a8 cd bT)
include hd nZ in
lemma LD (n a:H):
  Sc aj (aG cd base source a8 (af (n+1)) (af a))=
   Y (aG cd base source a8 (af n) (af (a+1))):=by
 simp [aG,Sc,nZ,bB,a7.de,an,
  Sd,af,Sg,fK,gM base hd,gz base hd]
include nZ in
lemma LF (a:H):
  Sc aj (aG cd base source a8 [] (af a))=
   Y (aG bT base source a8 [] (af a)):=by
 simp [aG,Sc,nZ,bB,a7.de,an,
  Sd,fK]
include hd nZ in
lemma ks (n a:H):
  (next (Sc aj))^[n+1] (Y (aG cd base source a8 (af n) (af a)))=
   Y (aG bT base source a8 [] (af (a+n))):=by
 induction n generalizing a with
 | zero=>exact LF aj base nZ a
 | succ n ih=>
  rw [Se]
  change (next (Sc aj))^[n+1]
   (Sc aj (aG cd base source a8 (af (n+1)) (af a)))=_
  rw [LD aj base hd nZ,ih,show a+1+n=a+(n+1) by omega]
end cy
end
section
namespace bX
open Computability
def encodeNatural (n:H):List Γ':=(encodeNat n).map Γ'.bit++[.comma]
def aS{n:H}(a:qZ2 n):List Γ':=
 (St fun v:Z n=>St fun w:Z n=>Γ'.bit (a v w)).flatten
def aE (a b:H){n:H}(c:qZ2 n):List Γ':=
 encodeNatural a++encodeNatural b++encodeNatural n++aS c
lemma rN{n:H}(a:qZ2 n):
  (aS a).length=n^2:=by
 simp [aS,List.length_flatten,Uk,SI,List.ofFn_const,pow_two]
lemma DI (a b:H){n:H}(c:qZ2 n):
  (aE a b c).length=
   (encodeNat a).length+(encodeNat b).length+(encodeNat n).length+3+n^2:=by
 simp only [aE,encodeNatural,Su,Th,
  List.length_singleton,rN]
 omega
lemma Jr (a b:H){n:H}(c:qZ2 n):
 (encodeNat a).length+(encodeNat b).length+(encodeNat n).length+3<=
  (aE a b c).length:=by rw [DI];omega
lemma uw (a b:H){n:H}(c:qZ2 n):
 n^2<=(aE a b c).length:=by rw [DI];omega
lemma y2 (a b:H){n:H}(c:qZ2 n):
  n<=(aE a b c).length:=by
  apply le_trans _ (uw a b c)
  by_cases h : n = 0
  · simp [h]
  · have : 1 <= n := Nat.one_le_iff_ne_zero.mpr h
    nlinarith
lemma w8 (p : qZ6) {n m : H} (h : n <= m) : p.eval n <= p.eval m := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simpa only [Tc] using add_le_add hp hq
 | monomial d a=>
  simpa only [Polynomial.eval_monomial] using
   SD a (TE h d)
end bX
end
section
namespace f8
open Computability Turing
open a7 (aQ ay an af aL)
open b3 (next bI)
open cy (pv gM fK gz)
variable{K Λ:Type}[DecidableEq K]
abbrev bU (K:Type):=Z 4 ↪ K
def aq (p:bU K) (a:qZ1 K) (d c b e:H0):=
 bI (bI a (p 2) (p 3) b e) (p 0) (p 1) d c
def cfg (a:Λ) (b:qZ1 K):cy.sS K Λ:=⟨Y a,false,b⟩
omit [DecidableEq K] in
lemma n7 (p:bU K) (i j:Z 4) (h:i≠j):p i≠p j:=
 fun he=>h (p.injective he)
lemma DL (a:qZ1 K){i j k:K}(b:k≠i) (c:k≠j)
  (x y z:H0):Sb (bI a i j x y) k z=
   bI (Sb a k z) i j x y:=by
  funext u
  by_cases h : u = k
  · subst u
    simp [bI, b, c]
  · simp [bI, Sb, h]
@[simp] private lemma QL (p:bU K) (base idx mat tmp out):
 aq p base idx mat tmp out (p 0)=idx:=pv ..
@[simp] private lemma QM (p:bU K) (base idx mat tmp out):
 aq p base idx mat tmp out (p 1)=mat:=gM _ (n7 p 0 1 (by decide)) _ _
@[simp] private lemma IL (p:bU K) (base idx mat tmp out):
 aq p base idx mat tmp out (p 2)=tmp:=by simp [aq,bI]
@[simp] private lemma A8 (p:bU K) (base idx mat tmp out):
 aq p base idx mat tmp out (p 3)=out:=by simp [aq,bI]
@[simp] private lemma RH (p:bU K) (base idx mat tmp out x):
  Sb (aq p base idx mat tmp out) (p 0) x=aq p base x mat tmp out:=
 fK ..
@[simp] private lemma RI (p:bU K) (base idx mat tmp out x):
  Sb (aq p base idx mat tmp out) (p 1) x=aq p base idx x tmp out:=
 gz _ (n7 p 0 1 (by decide)) ..
@[simp] private lemma OJ (p:bU K) (base idx mat tmp out x):
  Sb (aq p base idx mat tmp out) (p 2) x=aq p base idx mat x out:=by
 simp only [aq,DL _ (n7 p 2 0 (by decide)) (n7 p 2 1 (by decide)),
  fK]
@[simp] private lemma Di (p:bU K) (base idx mat tmp out x):
  Sb (aq p base idx mat tmp out) (p 3) x=aq p base idx mat tmp x:=by
 simp only [aq,DL _ (n7 p 3 0 (by decide)) (n7 p 3 1 (by decide)),
  gz _ (n7 p 2 3 (by decide))]
lemma lN (p:bU K) (base idx mat tmp out){k:K}(h:∀ i,k≠p i):
 aq p base idx mat tmp out k=base k:=by simp [aq,bI,h]
private def kS:Option aQ->Bool
 | some (.bit b)=>b
 | _=>false
def dB (p:bU K) (a b:Λ):ay K Λ:=
 .pop (p 0) (fun _ x=>x.isSome) (.branch id
  (.pop (p 1) (fun _ x=>kS x) (.push (p 2) .bit (an a)))
  (.peek (p 1) (fun _ x=>kS x) (.push (p 3) .bit (an b))))
def de (p:bU K) (b a:Λ):ay K Λ:=
 .peek (p 2) (fun _ x=>x.isSome) (.branch id
  (.pop (p 2) (fun _ x=>kS x)
   (.push (p 1) .bit (.push (p 0) (fun _=>aL) (an b)))) (an a))
variable (M:Λ->ay K Λ) (p:bU K) (dR aJ ag:Λ)
 (hf:M dR=dB p dR aJ) (hr:M aJ=de p aJ ag)
 (base:qZ1 K)
include hf hr in
lemma Nq (c:List Bool) (b:Bool) (a d:H0):
  (next (Sc M))^[2*c.length+2]
   (Y (cfg dR (aq p base (af c.length) (c.map .bit++.bit b::a) [] d)))=
   Y (cfg ag (aq p base (af c.length) (c.map .bit++.bit b::a) [] (.bit b::d))):=by
 let q:=fun (l:Λ) n mat tmp o=>Y (cfg l (aq p base (af n) mat tmp o))
 have f (xs:List Bool) (tmp:H0):
   (next (Sc M))^[xs.length+1] (q dR xs.length (xs.map .bit++.bit b::a) tmp d)=
   q aJ 0 (.bit b::a) ((xs.map .bit).reverse++tmp) (.bit b::d):=by
  induction xs generalizing tmp with
  | nil=>
   simp [q,next,cfg,Sc,hf,dB,an,kS,Sd,af]
  | cons x xs ih=>
   rw [Sl,Se]
   have h:next (Sc M) (q dR (xs.length+1) ((x::xs).map .bit++.bit b::a) tmp d)=
     q dR xs.length (xs.map .bit++.bit b::a) (.bit x::tmp) d:=by
    simp [q,next,cfg,Sc,hf,dB,an,kS,Sd,af,Sg]
   rw [h,ih]
   simp
 have e (xs:List Bool) (n:H) (mat o:H0):
   (next (Sc M))^[xs.length+1] (q aJ n mat (xs.map .bit) o)=
   q ag (n+xs.length) ((xs.map .bit).reverse++mat) [] o:=by
  induction xs generalizing n mat with
  | nil=>simp [q,next,cfg,Sc,hr,de,an,kS,Sd]
  | cons x xs ih=>
   rw [Sl,Se]
   have h:next (Sc M) (q aJ n mat ((x::xs).map .bit) o)=
     q aJ (n+1) (.bit x::mat) (xs.map .bit) o:=by
    simp [q,next,cfg,Sc,hr,de,an,kS,Sd,af,Sg]
   rw [h,ih]
   simp [SH,Sk 1]
 change (next (Sc M))^[2*c.length+2]
  (q dR c.length (c.map .bit++.bit b::a) [] d)=_
 rw [show 2*c.length+2=(c.length+1)+(c.length+1) by omega,Sf,f,
  Sj,<-Ve]
 have h:=e c.reverse 0 (.bit b::a) (.bit b::d)
 simpa [q,Ve] using h
include hf hr in
lemma Np (a:List Bool) (i:H) (c:i<a.length) (b:H0):
  (next (Sc M))^[2*i+2] (Y (cfg dR (aq p base (af i) (a.map .bit) [] b)))=
   Y (cfg ag (aq p base (af i) (a.map .bit) [] (.bit a[i]::b))):=by
 have e:a.take i++a[i]::a.drop (i+1)=a:=by
  rw [<-Tb c,TK]
 have d:=congrArg (List.map Γ'.bit) e
 simp only [TO,SG] at d
 have h:=Nq M p dR aJ ag hf hr base (a.take i) a[i]
  ((a.drop (i+1)).map .bit) b
 simpa only [UK,UR c.le,d] using h
def mY{n:H}(a:qZ2 n) (z:Z (n*n)):Bool:=
 a (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
lemma Mj{n:H}(a:qZ2 n):
  (St (mY a)).map Γ'.bit=bX.aS a:=by
 rw [Uk,List.ofFn_mul]
 unfold bX.aS
 apply congrArg List.flatten
 apply congrArg St
 funext i
 apply congrArg St
 funext j
 have h (z:Z (n*n)) (hz:z.val=i.val*n+j.val):mY a z=a i j:=by
  have b:z=finProdFinEquiv (i,j):=by
   apply Ty
   rw [hz]
   change i.val*n+j.val=j.val+n*i.val
   ac_rfl
  simp [b,mY]
 exact congrArg Γ'.bit (h _ rfl)
include hf hr in
lemma Lu{n:H}(a:qZ2 n) (u v:Z n) (b:H0):
  (next (Sc M))^[2*(u.val*n+v.val)+2]
   (Y (cfg dR (aq p base (af (u.val*n+v.val)) (bX.aS a) [] b)))=
   Y (cfg ag (aq p base (af (u.val*n+v.val)) (bX.aS a) []
    (.bit (a u v)::b))):=by
 let j:=finProdFinEquiv (u,v)
 have c:j.val=u.val*n+v.val:=by change v.val+n*u.val=u.val*n+v.val;ac_rfl
 have hj':j.val<(St (mY a)).length:=by simp
 have h:=Np M p dR aJ ag hf hr base (St (mY a)) j.val hj' b
 have d:(St (mY a))[j.val]=a u v:=by
  rw [UH]
  change mY a (finProdFinEquiv (u,v))=a u v
  simp [mY]
 rw [d,Mj,c] at h
 exact h
end f8
end
section
namespace bJ
open Computability Turing
open a7 (aQ ay af aL an)
open f8 (bU aq cfg)
open b3 (next)
def a0 (x:H):H0:=af x++[.comma]
def al (a:qZ5):H0:=a.flatMap a0
@[simp] lemma k5 (x:H):(a0 x).length=x+1:=by simp [a0,af]
@[simp] lemma Nv:al []=[]:=rfl
@[simp] lemma jk (x:H) (xs):al (x::xs)=a0 x++al xs:=rfl
@[simp] lemma oa (xs ys):al (xs++ys)=al xs++al ys:=by simp [al]
lemma P2 (x:H) (s:H0):
  af x++aL::s=af (x+1)++s:=by
 unfold af
 rw [SE,Sh]
 rfl
@[simp] private lemma RV (x:H):(af x).count .comma=0:=by
 simp [af,List.count_replicate]
@[simp] private lemma Rz (xs:qZ5):(al xs).count .comma=xs.length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp [a0,List.count_append,ih]
lemma Nw (a:qZ5) (s:aQ) (h:s∈al a):
  s=aL∨s=.comma:=by
 obtain⟨x,_,hs⟩:=List.mem_flatMap.mp h
 rcases List.mem_append.mp hs with ht | hc
 · exact Or.inl (List.mem_replicate.mp ht).2
 · exact Vt (List.mem_singleton.mp hc)
variable{K Λ:Type}[DecidableEq K]
def lr (p:bU K) (a b:Λ):ay K Λ:=
 .peek (p 0) (fun _ x=>x.isSome) (.branch id
  (.pop (p 1) (fun _ x=>decide (x=Y .comma)) (.branch id
   (.pop (p 0) (fun _ _=>false) (.push (p 2) (fun _=>.comma) (an a)))
   (.push (p 2) (fun _=>aL) (an a))))
  (.peek (p 1) (fun _ x=>decide (x=Y .comma)) (.branch id (an b)
   (.pop (p 1) (fun _ _=>false)
    (.push (p 2) (fun _=>aL) (.push (p 3) (fun _=>aL) (an a)))))))
def de (p:bU K) (a b:Λ):ay K Λ:=
 .peek (p 2) (fun _ x=>x.isSome) (.branch id
  (.pop (p 2) (fun _ x=>decide (x=Y .comma)) (.branch id
   (.push (p 1) (fun _=>.comma) (.push (p 0) (fun _=>aL) (an a)))
   (.push (p 1) (fun _=>aL) (an a)))) (an b))
variable (M:Λ->ay K Λ) (p:bU K) (dC aJ ag:Λ)
 (hs:M dC=lr p dC aJ) (hr:M aJ=de p aJ ag)
 (base:qZ1 K)
private def q (l:Λ) (i:H) (c b a:H0):=
 Y (cfg l (aq p base (af i) c b a))
include hs in
lemma OX (x i:H) (a b c:H0):
  (next (Sc M))^[x+1] (q p base dC (i+1) (a0 x++a) b c)=
   q p base dC i a ((a0 x).reverse++b) c:=by
 induction x generalizing b with
 | zero=>
  simp [q,next,cfg,Sc,hs,lr,Sd,an,a0,af,Sg]
 | succ x ih=>
  have h:next (Sc M) (q p base dC (i+1) (a0 (x+1)++a) b c)=
    q p base dC (i+1) (a0 x++a) (aL::b) c:=by
   simp [q,next,cfg,Sc,hs,lr,Sd,an,a0,af,Sg]
  rw [Se,h,ih]
  simp [a0,af,Sg,Sh]
include hs in
lemma OY (a:qZ5) (b c d:H0):
  (next (Sc M))^[(al a).length]
   (q p base dC a.length (al a++b) c d)=
   q p base dC 0 b ((al a).reverse++c) d:=by
 induction a generalizing c with
 | nil=>simp
 | cons x a ih=>
  rw [jk,Su,k5,Sk,Sf,
   Sh,Sl,OX M p dC aJ hs,ih]
  simp [Sh]
include hs in
lemma Gz (x a:H) (b c:H0):
  (next (Sc M))^[x+1] (q p base dC 0 (a0 x++b) c (af a))=
   q p base aJ 0 (.comma::b) (af x++c) (af (a+x)):=by
 induction x generalizing a c with
 | zero=>simp [q,next,cfg,Sc,hs,lr,Sd,an,a0,af]
 | succ x ih=>
  have h:next (Sc M) (q p base dC 0 (a0 (x+1)++b) c (af a))=
    q p base dC 0 (a0 x++b) (aL::c) (af (a+1)):=by
   simp [q,next,cfg,Sc,hs,lr,Sd,an,a0,af,Sg]
  rw [Se,h,ih,P2,show a+1+x=a+(x+1) by omega]
include hr in
lemma sR (c:H0) (d:∀ z∈c,z=aL∨z=.comma)
  (i:H) (b a:H0):
  (next (Sc M))^[c.length+1] (q p base aJ i b c a)=
   q p base ag (i+c.count .comma) (c.reverse++b) [] a:=by
 induction c generalizing i b with
 | nil=>simp [q,next,cfg,Sc,hr,de,Sd,an]
 | cons z zs ih=>
    have f := d z Ub
    have e : ∀ w ∈ zs, w = aL ∨ w = .comma := fun w hw => d w (TM _ hw)
    rw [Sl, Se]
    rcases f with rfl | rfl
    · have h : next (Sc M) (q p base aJ i b (aL :: zs) a) =
          q p base aJ i (aL :: b) zs a := by
        simp [q, next, cfg, Sc, hr, de, Sd, an]
      rw [h, ih e]
      simp
    · have h : next (Sc M) (q p base aJ i b (.comma :: zs) a) =
          q p base aJ (i+1) (.comma :: b) zs a := by
        simp [q, next, cfg, Sc, hr, de, Sd, an, af, Sg]
      rw [h, ih e]
      simp [SH, Sk 1]
include hs hr in
lemma O5 (b:qZ5) (x a:H) (c:H0):
  (next (Sc M))^[2*((al b).length+x)+2]
   (Y (cfg dC (aq p base (af b.length) (al b++a0 x++c) [] (af a))))=
   Y (cfg ag (aq p base (af b.length) (al b++a0 x++c) [] (af (a+x)))):=by
 let d:=af x++(al b).reverse
 have e:∀ z∈d,z=aL∨z=.comma:=by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact Or.inl (List.mem_replicate.mp h).2
  · exact Nw b z (List.mem_reverse.mp h)
 have f:=sR M p aJ ag hr base d e 0 (.comma::c) (af (a+x))
 have g:2*((al b).length+x)+2=(d.length+1)+((x+1)+(al b).length):=by
  simp only [d,Su,SL,af,Sn]
  omega
 change (next (Sc M))^[_] (q p base dC b.length (al b++a0 x++c) [] (af a))=_
 rw [g,Sf,Sf _ (x+1) (al b).length,
  Sh,OY M p dC aJ hs,Sj,Gz M p dC aJ hs]
 simpa [d,af,a0,List.count_append,List.count_reverse,List.count_replicate,
  Tp,Sh,q] using f
include hs hr in
lemma sg (b:qZ5) (i:H) (d:i<b.length) (a:H):
  (next (Sc M))^[2*((al (b.take i)).length+b[i])+2]
   (Y (cfg dC (aq p base (af i) (al b) [] (af a))))=
   Y (cfg ag (aq p base (af i) (al b) [] (af (a+b[i])))):=by
 have h:b.take i++b[i]::b.drop (i+1)=b:=by
  rw [<-Tb d,TK]
 have c:=congrArg al h
 simp only [oa,jk] at c
 have e:=O5 M p dC aJ ag hs hr base (b.take i) b[i] a (al (b.drop (i+1)))
 simpa only [Sh,c,UK,UR d.le] using e
end bJ
end
section
namespace bf
open Computability Turing
open a7 (aQ ay an af aL)
open b3 (next bI)
open cy (bB pv gM fK gz)
variable{K Λ:Type}[DecidableEq K]
structure AddPorts (K:Type) where
 src:K
 dst:K
 tmp:K
 sd:src≠dst
 ts:tmp≠src
 td:tmp≠dst
def cfg (a:Λ) (b:qZ1 K):cy.sS K Λ:=
 ⟨Y a,false,b⟩
def AddPorts.aq (p:AddPorts K) (b:qZ1 K) (s a t:H0):=
 bI (Sb b p.tmp t) p.src p.dst s a
lemma A4 (a:qZ1 K){s d k:K}
  (g:k≠s) (h:k≠d) (c e b:H0):
  Sb (bI a s d c e) k b=
   bI (Sb a k b) s d c e:=by
  funext i
  by_cases f : i = k
  · subst i
    simp [bI, g, h]
  · simp [bI, Sb, f]
@[simp] private lemma A9 (p:AddPorts K) (base s a t):
 p.aq base s a t p.src=s:=pv ..
@[simp] private lemma QK (p:AddPorts K) (base s a t):
 p.aq base s a t p.dst=a:=gM _ p.sd _ _
@[simp] private lemma IL (p:AddPorts K) (base s a t):
 p.aq base s a t p.tmp=t:=by simp [AddPorts.aq,bI,p.ts,p.td]
@[simp] private lemma Dk (p:AddPorts K) (base s a t x):
 Sb (p.aq base s a t) p.src x=p.aq base x a t:=fK ..
@[simp] private lemma RG (p:AddPorts K) (base s a t x):
 Sb (p.aq base s a t) p.dst x=p.aq base s x t:=gz _ p.sd ..
@[simp] private lemma OJ (p:AddPorts K) (base s a t x):
  Sb (p.aq base s a t) p.tmp x=p.aq base s a x:=by
 simp [AddPorts.aq,A4 _ p.ts p.td,UQ]
lemma lN (p:AddPorts K) (base s a t){i:K}(c:i≠p.src)
  (d:i≠p.dst) (b:i≠p.tmp):p.aq base s a t i=base i:=by
 simp [AddPorts.aq,bI,c,d,Ss b]
lemma zF (p:AddPorts K) (base s a t x){i:K}
  (c:i≠p.src) (d:i≠p.dst) (b:i≠p.tmp):
  Sb (p.aq base s a t) i x=
   p.aq (Sb base i x) s a t:=by
 rw [AddPorts.aq,A4 _ c d]
 congr 1
 exact (Function.update_comm b _ _ _).symm
def cJ (p:AddPorts K) (a b:Λ):ay K Λ:=
 .pop p.src (fun _ x=>x.isSome) (.branch id
  (.push p.dst (fun _=>aL) (.push p.tmp (fun _=>aL) (an a))) (an b))
lemma ke (M:Λ->ay K Λ) (p:AddPorts K) (e c f:Λ)
  (h:M e=cJ p e c)
  (g:M c=bB p.tmp p.src c f)
  (b:qZ1 K) (n a:H):
  (next (Sc M))^[2*n+2] (Y (cfg e (p.aq b (af n) (af a) [])))=
   Y (cfg f (p.aq b (af n) (af (a+n)) [])):=by
 let q:=fun (l:Λ) s d t=>Y (cfg l (p.aq b (af s) (af d) (af t)))
 have o (s d t:H):next (Sc M) (q e (s+1) d t)=q e s (d+1) (t+1):=by
  simp [q,next,cfg,Sc,h,cJ,an,Sd,af,Sg]
 have i (d t:H):next (Sc M) (q e 0 d t)=q c 0 d t:=by
  simp [q,next,cfg,Sc,h,cJ,an,Sd,af]
 have r (s d t:H):(next (Sc M))^[s+1] (q e s d t)=
   q c 0 (d+s) (t+s):=by
  induction s generalizing d t with
  | zero=>simpa using i d t
  | succ s ih=>
   rw [Se,o,ih]
   congr 1<;>omega
 have k (s d t:H):next (Sc M) (q c s d (t+1))=q c (s+1) d t:=by
  simp [q,next,cfg,Sc,g,bB,a7.de,
   an,Sd,af,Sg]
 have m (s d:H):next (Sc M) (q c s d 0)=q f s d 0:=by
  simp [q,next,cfg,Sc,g,bB,a7.de,
   an,Sd,af]
 have j (s d t:H):(next (Sc M))^[t+1] (q c s d t)=q f (s+t) d 0:=by
  induction t generalizing s with
  | zero=>simpa using m s d
  | succ t ih=>
   rw [Se,k,ih]
   congr 1
   omega
 change (next (Sc M))^[2*n+2] (q e n a 0)=q f n (a+n) 0
 rw [show 2*n+2=(n+1)+(n+1) by omega,Sf,r,Si,
  j,Si]
lemma hY (M:Λ->ay K Λ) (p:AddPorts K) (c b d:Λ)
  (f:M c=cJ p c b)
  (e:M b=bB p.tmp p.src b d)
  (a:qZ1 K) (n:H):
  (next (Sc M))^[2*n+2] (Y (cfg c (p.aq a (af n) [] [])))=
   Y (cfg d (p.aq a (af n) (af n) [])):=by
 simpa only [Si,show af 0=[] from rfl] using ke M p c b d f e a n 0
def v8 (M:Λ->ay K Λ) (p:AddPorts K) (d c e:Λ)
  (g:M d=cJ p d c) (f:M c=bB p.tmp p.src c e)
  (b:qZ1 K) (x a:H):
  Sa (Sc M) (cfg d (p.aq b (af x) (af a) []))
   (Y (cfg e (p.aq b (af x) (af (a+x)) []))) (2*x+2):=
 ⟨⟨_,ke M p d c e g f b x a⟩,le_rfl⟩
structure c1 (K:Type) extends AddPorts K where
 ee:K
 aU:K
 l8:ee≠aU
 js:ee≠src∧ee≠dst∧ee≠tmp
 jm:aU≠src∧aU≠dst∧aU≠tmp
def c1.aq (p:c1 K) (a:qZ1 K) (x acc b n c:H0):=
 p.toAddPorts.aq (bI a p.ee p.aU n c) x acc b
@[simp] private lemma QT (p:c1 K) (base x a t n s):
  p.aq base x a t n s p.ee=n:=by
 rw [c1.aq,lN _ _ _ _ _ p.js.1 p.js.2.1 p.js.2.2]
 exact pv ..
@[simp] private lemma QR (p:c1 K) (base x a t n s):
  p.aq base x a t n s p.aU=s:=by
 rw [c1.aq,lN _ _ _ _ _ p.jm.1 p.jm.2.1 p.jm.2.2]
 exact gM _ p.l8 _ _
@[simp] private lemma RN (p:c1 K) (base x a t n s v):
  Sb (p.aq base x a t n s) p.ee v=p.aq base x a t v s:=by
 simp only [c1.aq,zF _ _ _ _ _ _ p.js.1
  p.js.2.1 p.js.2.2,fK]
@[simp] private lemma RL (p:c1 K) (base x a t n s v):
  Sb (p.aq base x a t n s) p.aU v=p.aq base x a t n v:=by
 simp only [c1.aq,zF _ _ _ _ _ _ p.jm.1
  p.jm.2.1 p.jm.2.2,gz _ p.l8]
def ig (p:c1 K) (a b:Λ):ay K Λ:=
 .pop p.ee (fun _ x=>x.isSome) (.branch id
  (.push p.aU (fun _=>aL) (an a)) (an b))
lemma n1 (M:Λ->ay K Λ) (p:c1 K)
  (e c g d f:Λ)
  (i:M e=ig p c d)
  (t:M c=cJ p.toAddPorts c g)
  (y:M g=bB p.tmp p.src g e)
  (j:M d=bB p.aU p.ee d f)
  (b:qZ1 K) (x n a:H):
  (next (Sc M))^[n*(2*x+4)+2]
   (Y (cfg e (p.aq b (af x) (af a) [] (af n) [])))=
   Y (cfg f (p.aq b (af x) (af (a+n*x)) [] (af n) [])):=by
 let q:=fun (l:Λ) n s a=>Y (cfg l (p.aq b (af x) (af a) [] (af n) (af s)))
 have w (n s a:H):next (Sc M) (q e (n+1) s a)=q c n (s+1) a:=by
  simp [q,next,cfg,Sc,i,ig,an,Sd,af,Sg]
 have o (s a:H):next (Sc M) (q e 0 s a)=q d 0 s a:=by
  simp [q,next,cfg,Sc,i,ig,an,Sd,af]
 have u (n s a:H):(next (Sc M))^[2*x+2] (q c n s a)=q e n s (a+x):=
  ke M p.toAddPorts c g e t y
   (bI b p.ee p.aU (af n) (af s)) x a
 have r (n s a:H):(next (Sc M))^[n*(2*x+3)+1] (q e n s a)=
   q d 0 (s+n) (a+n*x):=by
  induction n generalizing s a with
  | zero=>simpa using o s a
  | succ n ih=>
   have h:(n+1)*(2*x+3)+1=(n*(2*x+3)+1)+((2*x+2)+1):=by
    rw [Us,Vp]
    omega
   rw [h,Sf,Se (next (Sc M)) (2*x+2),
    w,u,ih,Us,Vp]
   congr 1<;>omega
 have m (n s a:H):next (Sc M) (q d n (s+1) a)=q d (n+1) s a:=by
  simp [q,next,cfg,Sc,j,bB,a7.de,
   an,Sd,af,Sg]
 have v (n a:H):next (Sc M) (q d n 0 a)=q f n 0 a:=by
  simp [q,next,cfg,Sc,j,bB,a7.de,
   an,Sd,af]
 have k (n s a:H):(next (Sc M))^[s+1] (q d n s a)=q f (n+s) 0 a:=by
  induction s generalizing n with
  | zero=>simpa using v n a
  | succ s ih=>
   rw [Se,m,ih]
   congr 1
   omega
 have h:n*(2*x+4)+2=(n+1)+(n*(2*x+3)+1):=by ring
 change (next (Sc M))^[n*(2*x+4)+2] (q e n 0 a)=q f n 0 (a+n*x)
 rw [h,Sf,r,Si,k,Si]
def LI (M:Λ->ay K Λ) (p:c1 K)
  (d c f e g:Λ) (h:M d=ig p c e)
  (k:M c=cJ p.toAddPorts c f)
  (j:M f=bB p.tmp p.src f d) (i:M e=bB p.aU p.ee e g)
  (b:qZ1 K) (x n a:H):
  Sa (Sc M)
   (cfg d (p.aq b (af x) (af a) [] (af n) []))
   (Y (cfg g (p.aq b (af x) (af (a+n*x)) [] (af n) [])))
   (n*(2*x+4)+2):=
 ⟨⟨_,n1 M p d c f e g h k j i b x n a⟩,le_rfl⟩
end bf
end
section
namespace ck
open Computability Turing
open a7 (aQ ay an)
open bf (AddPorts cfg)
open bJ (al)
open b3 (next)
variable{K Λ:Type}[DecidableEq K]
def c6 (k:K) (c:ay K Λ) (d:aQ->ay K Λ):ay K Λ:=
 let a:=fun s=>TM2.Stmt.pop k (fun _ _=>false) (d s)
 let b:=fun s yes no=>TM2.Stmt.peek k (fun _ x=>decide (x=Y s)) (.branch id yes no)
 .peek k (fun _ x=>x.isSome) (.branch id
  (b .comma (a .comma) (b (.bit true) (a (.bit true))
   (b (.bit false) (a (.bit false)) (b .bra (a .bra)
    (b .ket (a .ket) (a .blank)))))) c)
def dB (p:AddPorts K) (a b:Λ):ay K Λ:=
 c6 p.src (an b) fun s=>.push p.tmp (fun _=>s) (an a)
def dW (p:AddPorts K) (b a:Λ):ay K Λ:=
 c6 p.tmp (an a) fun s=>.push p.src (fun _=>s) (.push p.dst (fun _=>s) (an b))
variable (M:Λ->ay K Λ) (p:AddPorts K) (dR aR ag:Λ)
 (hf:M dR=dB p dR aR) (hb:M aR=dW p aR ag)
 (base:qZ1 K)
private def q (l:Λ) (s d t:H0):=Y (cfg l (p.aq base s d t))
include hf in
lemma Iq (c a dst:H0):
  (next (Sc M))^[c.length+1] (q p base dR c dst a)=
   q p base aR [] dst (c.reverse++a):=by
 induction c generalizing a with
 | nil=>simp [q,next,cfg,Sc,hf,dB,c6,Sd,an]
 | cons z zs ih=>
  have h:next (Sc M) (q p base dR (z::zs) dst a)=
    q p base dR zs dst (z::a):=by
   cases z with
   | bit b=>cases b<;>simp [q,next,cfg,Sc,hf,dB,c6,Sd,an]
   | _=>simp [q,next,cfg,Sc,hf,dB,c6,Sd,an]
  rw [Sl,Se,h,ih]
  simp
include hb in
lemma Et (a src dst:H0):
  (next (Sc M))^[a.length+1] (q p base aR src dst a)=
   q p base ag (a.reverse++src) (a.reverse++dst) []:=by
 induction a generalizing src dst with
 | nil=>simp [q,next,cfg,Sc,hb,dW,c6,Sd,an]
 | cons z zs ih=>
  have h:next (Sc M) (q p base aR src dst (z::zs))=
    q p base aR (z::src) (z::dst) zs:=by
   cases z with
   | bit b=>cases b<;>simp [q,next,cfg,Sc,hb,dW,c6,Sd,an]
   | _=>simp [q,next,cfg,Sc,hb,dW,c6,Sd,an]
  rw [Sl,Se,h,ih]
  simp
include hf hb in
lemma eI (a b:H0):
  (next (Sc M))^[2*a.length+2] (Y (cfg dR (p.aq base a b [])))=
   Y (cfg ag (p.aq base a (a++b) [])):=by
 change (next (Sc M))^[_] (q p base dR a b [])=_
 rw [show 2*a.length+2=(a.length+1)+(a.length+1) by omega,Sf,
  Iq M p dR aR hf,Sj]
 simpa [q] using Et M p aR ag hb base a.reverse [] b
end ck
end
section
namespace d3
open Turing
open a7 (aQ aL ay af an)
open bf (AddPorts cfg)
open b3 (next)
variable{K Λ:Type}[DecidableEq K]
def eT (p:AddPorts K) (b:Λ) (a:Ordering->Λ):ay K Λ:=
 .peek p.src (fun _ s=>s.isSome) (.branch id
  (.peek p.dst (fun _ s=>s.isSome) (.branch id
   (.pop p.src (fun v _=>v) (.pop p.dst (fun v _=>v)
    (.push p.tmp (fun _=>aL) (an b))))
   (an (a .gt))))
  (.peek p.dst (fun _ s=>s.isSome) (.branch id (an (a .lt)) (an (a .eq)))))
def eW (p:AddPorts K) (a bT:Λ):ay K Λ:=
 .pop p.tmp (fun _ s=>s.isSome) (.branch id
  (.push p.src (fun _=>aL) (.push p.dst (fun _=>aL) (an a)))
  (an bT))
lemma qS (M:Λ->ay K Λ) (p:AddPorts K) (aF:Λ)
  (d e:Ordering->Λ) (v:M aF=eT p aF d)
  (l:∀ o,M (d o)=eW p (d o) (e o))
  (c:qZ1 K) (a b:H):
  (next (Sc M))^[2*min a b+2] (Y (cfg aF (p.aq c (af a) (af b) [])))=
   Y (cfg (e (compare a b)) (p.aq c (af a) (af b) [])):=by
 let q:=fun (pc:Λ) (x y t:H)=>Y (cfg pc (p.aq c (af x) (af y) (af t)))
 have f (x y t:H):next (Sc M) (q aF (x+1) (y+1) t)=q aF x y (t+1):=by
  simp [q,next,cfg,Sc,v,eT,Sd,an,af,Sg]
 have n (k x y t:H):(next (Sc M))^[k] (q aF (x+k) (y+k) t)=q aF x y (t+k):=by
  induction k generalizing t with
  | zero=>simp
  | succ k ih=>
   rw [Se,show x+(k+1)=(x+k)+1 by omega,
    show y+(k+1)=(y+k)+1 by omega,f,ih,show t+1+k=t+(k+1) by omega]
 have m (x y t:H) (i:x=0∨y=0):
   next (Sc M) (q aF x y t)=q (d (compare x y)) x y t:=by
  cases x<;>cases y<;>simp_all [q,next,cfg,Sc,eT,Sd,
   an,af,Sg,Sy]
 have w (o:Ordering) (x y t:H):
   next (Sc M) (q (d o) x y (t+1))=q (d o) (x+1) (y+1) t:=by
  simp [q,next,cfg,Sc,l,eW,Sd,an,af,Sg]
 have u (o:Ordering) (x y:H):
   next (Sc M) (q (d o) x y 0)=q (e o) x y 0:=by
  simp [q,next,cfg,Sc,l,eW,Sd,an,af]
 have s (o:Ordering) (t x y:H):(next (Sc M))^[t+1] (q (d o) x y t)=
   q (e o) (x+t) (y+t) 0:=by
  induction t generalizing x y with
  | zero=>simpa using u o x y
  | succ t ih=>
   rw [Se,w,ih,show x+1+t=x+(t+1) by omega,
    show y+1+t=y+(t+1) by omega]
 let k:=min a b
 let x:=a-k
 let y:=b-k
 have h:x+k=a:=by dsimp [x,k];omega
 have g:y+k=b:=by dsimp [y,k];omega
 have i:x=0∨y=0:=by dsimp [x,y,k];omega
 have r:compare x y=compare a b:=by
  rw [<-h,<-g]
  simp [Sy]
 have j:=n k x y 0
 rw [h,g,Si] at j
 change (next (Sc M))^[2*k+2] (q aF a b 0)=q (e (compare a b)) a b 0
 rw [show 2*k+2=(k+1)+(k+1) by omega,Sf,
  SB (next (Sc M)) k (q aF a b 0),j,
  m x y k i,s,h,g,r]
lemma g2 (M:Λ->ay K Λ) (p:AddPorts K) (aF:Λ)
  (d e:Ordering->Λ) (i:M aF=eT p aF d)
  (f:∀ o,M (d o)=eW p (d o) (e o))
  (c:qZ1 K) (a b:H) (l:c p.src=af a)
  (h:c p.dst=af b) (j:c p.tmp=[]):
  (next (Sc M))^[2*min a b+2] (Y (cfg aF c))=
   Y (cfg (e (compare a b)) c):=by
 have g:p.aq c (af a) (af b) []=c:=by
  funext k
  by_cases h₁:k=p.src
  · subst k;simp [l]
  by_cases h₂:k=p.dst
  · subst k;simp [h]
  by_cases h₃:k=p.tmp
  · subst k;simp [j]
  exact bf.lN p c _ _ _ h₁ h₂ h₃
 simpa only [g] using qS M p aF d e i f c a b
end d3
end
section
namespace cS
open ea iN
abbrev a3 (m:H):=qZ3 m
abbrev bx (m:H):=qZ2 m
def dN{n:H}(A:bx n) (a m:H) (b:a+m<=n):bx m:=
 fun i j=>A ⟨a+i.val,by omega⟩ ⟨a+j.val,by omega⟩
def mE {k m : H} (a : k <= m) : Z k ⊕ Z (m-k) ≃ Z m :=
 finSumFinEquiv.trans (finCongr (by omega))
def gm {m k : H} (c : k <= m) (b : a3 k) (a : a3 (m-k)) : a3 m :=
 (mE c).symm.trans ((b.sumCongr a).trans (mE c))
lemma BL {m k : H} (c : k <= m) (a : a3 k) (b : a3 (m-k))
  (i:Z m) (e:i.val<k):
  (gm c a b i).val=(a ⟨i.val,e⟩).val:=by
 let u:Z k:=⟨i.val,e⟩
 have d:mE c (Sum.inl u)=i:=Ty rfl
 change ((mE c) ((a.sumCongr b) ((mE c).symm i))).val=(a u).val
 rw [<-d,TG]
 rfl
lemma BM {m k : H} (c : k <= m) (b : a3 k) (a : a3 (m-k))
  (i : Z m) (e : k <= i.val) :
  (gm c b a i).val=k+(a ⟨i.val-k,by omega⟩).val:=by
 let v:Z (m-k):=⟨i.val-k,by omega⟩
 have d:mE c (Tg v)=i:=by
  apply Ty
  change k+(i.val-k)=i.val
  omega
 change ((mE c) ((b.sumCongr a) ((mE c).symm i))).val=k+(a v).val
 rw [<-d,TG]
 rfl
lemma HP {m k : H} (e : k <= m) (b : a3 k) (a : a3 (m-k))
  (c:a3 m)
  (f:∀ i:Z m,∀ d:i.val < k,(c i).val=(b ⟨i.val,d⟩).val)
  (g : ∀ i : Z m, ∀ d : k ≤ i.val, (c i).val = k + (a ⟨i.val-k, by omega⟩).val) :
  c=gm e b a:=by
 ext i
 by_cases d:i.val<k
 · exact (f i d).trans (BL e b a i d).symm
 · exact (g i (by omega)).trans (BM e b a i (by omega)).symm
abbrev f6 (m:H):=
 ∀ (k:H),0 < k->k < m->a3 k×a3 (m-k)
private def b2{m:H}(b:f6 m) (i:Z m):a3 m:=
 if hp:0 < i.val then
  let a:=b i.val hp i.isLt
  gm i.isLt.le a.1 a.2
 else Sq _
def gw{m:H}(A:bx m) (b:a3 m) (a:f6 m):a3 m:=
 cP (cost A) b ((Sr m).map (b2 a))
lemma Fv{m:H}(A:bx m) (a:a3 m) (b:f6 m):
 cost A (gw A a b)<=cost A a:=zT _ _ _ Ub
lemma Fw{m:H}(A:bx m) (d:a3 m) (c:f6 m)
  (k:H) (b:0 < k) (a:k < m):
  cost A (gw A d c)<=
   cost A (gm a.le (c k b a).1 (c k b a).2):=by
 apply zT
 apply TM
 apply List.mem_map.mpr
 exact⟨⟨k,a⟩,TP _,by simp [b2,b]⟩
def eX{n:H}(A:bx n)
  (b:∀ a m,a+m≤n->a3 m) (a m:H) (h:a+m≤n):a3 m:=
 gw (dN A a m h) (b a m h) (fun k t9 hlt=>
  (eX A b a k (by omega),eX A b (a+k) (m-k) (by omega)))
termination_by m
decreasing_by all_goals omega
lemma O0{n:H}(A:bx n) (b:∀ a m,a+m≤n->a3 m)
  (a m:H) (h:a+m<=n):
  cost (dN A a m h) (eX A b a m h)<=cost (dN A a m h) (b a m h):=by
 rw [eX]
 apply Fv
lemma O1{n:H}(A:bx n) (d:∀ a m,a+m≤n->a3 m)
  (a m : H) (h : a+m <= n) (l : 2 <= m) (k : H)
  (g : (m+2)/3 <= k) (j : k <= (2*m)/3) (c : a3 m)
  (e:∀ i:Z m,∀ hi:i.val<k,
   (c i).val = (eX A d a k (by omega) ⟨i.val, hi⟩).val)
  (f : ∀ i : Z m, ∀ hi : k ≤ i.val,
   (c i).val=k+(eX A d (a+k) (m-k) (by omega) ⟨i.val-k,by omega⟩).val):
  cost (dN A a m h) (eX A d a m h)<=cost (dN A a m h) c:=by
 have b:k < m:=by omega
 rw [HP b.le (eX A d a k (by omega))
  (eX A d (a+k) (m-k) (by omega)) c e f]
 conv_lhs=>rw [eX]
 exact Fw _ _ _ k (by omega) b
end cS
end
section
namespace bP
open cS
abbrev c2:=List (Σ m:H,List (a3 m))
def dh? (a m:H):c2->Option (a3 m)
 | []=>none
 |⟨aD,row⟩::older=>
  if eq:aD=m then ((eq ▸ row):List (a3 m))[a]? else dh? a m older
def a6 (b:c2) (a m:H):a3 m:=
 (dh? a m b).getD (Sq _)
abbrev e3 (n:H):=∀ a m,a+m≤n->a3 m
def lV{n:H}(A:bx n) (c:e3 n) (m:H) (d:m<=n)
  (b:c2):List (a3 m):=
 St (fun a:Z (n+1-m)=>
  gw (dN A a.val m (by omega)) (c a.val m (by omega))
   (fun k _ _=>(a6 b a.val k,a6 b (a.val+k) (m-k))))
def dk{n:H}(A:bx n) (a:e3 n):
  (dS:H)->dS<=n+1->c2
 | 0,_=>[]
 | m+1,h=>
  let b:=dk A a m (by omega)
  ⟨m,lV A a m (by omega) b⟩::b
lemma rJ{n:H}(A:bx n) (f:e3 n) (e:H)
  (g:e<=n+1) (a m:H) (h:a+m<=n) (l:m<e):
  dh? a m (dk A f e g)=Y (eX A f a m h):=by
 induction e generalizing a m with
 | zero=>omega
 | succ d ih=>
    have o : d <= n := by omega
    by_cases i : d = m
    · subst m
      have j : a < n+1-d := by omega
      simp [dk, dh?, lV, j]
      rw [eX]
      congr 1
      funext k hp hk
      have c := ih (by omega) a k (by omega) hk
      have b := ih (by omega) (a+k) (d-k) (by omega) (by omega)
      simp only [a6, c, b, Tx]
    · simp only [dk, dh?, dif_neg i]
      exact ih (by omega) a m h (by omega)
def j1{n:H}(A:bx n) (a:e3 n):a3 n:=
 a6 (dk A a (n+1) le_rfl) 0 n
lemma CN{n:H}(A:bx n) (a:e3 n):
  j1 A a=eX A a 0 n (Si n).le:=by
 simp only [j1,a6,rJ A a (n+1) le_rfl 0 n (by omega) (by omega),
  Tx]
def k3 (a:c2):H:=(a.map (fun r=>r.2.length)).sum
lemma AN{n:H}(A:bx n) (b:e3 n) (a:H)
  (h:a<=n+1):
  k3 (dk A b a h)=∑ m∈Tu a,(n+1-m):=by
 induction a with
 | zero=>simp [dk,k3]
 | succ d ih=>
  change (lV A b d (by omega) (dk A b d (by omega))).length+
   k3 (dk A b d (by omega))=_
  rw [ih,Ug]
  simp [lV,Sk]
lemma Ix{n:H}(A:bx n) (a:e3 n):
  k3 (dk A a (n+1) le_rfl)=(n+2).choose 2:=by
 rw [AN]
 calc
  _=∑ m∈Tu (n+1),((n+1-1-m)+1):=by
   apply Up rfl
   intro m hm
   have:=Finset.mem_range.mp hm
   omega
  _=∑ m∈Tu (n+1),(m+1):=Finset.sum_range_reflect (fun m=>m+1) _
  _=(n+2).choose 2:=by simpa using Nat.sum_range_add_choose n 1
end bP
end
section
open scoped BigOperators
namespace OMA.oz
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
lemma BJ{n:H}{b:qZ2 n}
  (c:IsTournament ⟨n,b⟩) {m:H} (a:Z m ↪ Z n):
  IsTournament ⟨m,fun i j=>b (a i) (a j)⟩:=
 ⟨fun i=>c.1 (a i),fun i j hij=>c.2 (a i) (a j) (a.injective.ne hij)⟩
lemma tN{n:H}(a:qZ2 n) (b c:qZ3 n):
  cost a (b.trans c)=cost (fun i j=>a (b.symm i) (b.symm j)) c:=by
 unfold cost
 apply Uj (b.prodCongr b)
 rintro⟨u,v⟩;simp only [SY,SA,true_and];simp
lemma n9{n:H}(a:qZ3 n) (v:Z n):
  (a v).val=(Finset.univ.filter (fun u:Z n=>a u<a v)).card:=by
 rw [<-Fin.card_Iio (a v)]
 apply Uj a.symm
 intro i;simp
lemma LJ{α:Type*}[DecidableEq α] (A B:Finset α):
  Te ((A.card:ℤ) - (B.card:ℤ))<=
   (A \ B).card+(B \ A).card:=by
 have a:=UE A B
 have b:=UE B A
 rw [Finset.inter_comm B A] at b;omega
lemma AC{α:Type}[Fintype α] [DecidableEq α] (P Q W:α->α->Prop)
  [DecidableRel P] [DecidableRel Q] [DecidableRel W]
  (l:∀ i j,P i j∧¬Q i j↔W i j) (m:∀ i j,Q i j∧¬P i j↔W j i):
  (∑ j,Te (((Finset.univ.filter (P · j)).card:ℤ)-(Finset.univ.filter (Q · j)).card))<=
  2*((Sz:Finset (α×α)).filter (fun e=>W e.1 e.2)).card:=by
 have d (p q z:α->Prop) [DecidablePred p] [DecidablePred q] [DecidablePred z]
   (h:∀ i,p i∧¬q i↔z i):Finset.univ.filter p \ Finset.univ.filter q=Finset.univ.filter z:=by
  ext i;simpa using h i
 have g j:=LJ (Finset.univ.filter (P · j)) (Finset.univ.filter (Q · j))
 simp_rw [d _ _ _ (l · _),d _ _ _ (m · _)] at g
 apply (SQ (fun j _=>g j)).trans_eq
 let b (x y:α):H:=if W x y then 1 else 0
 have a j:(Finset.univ.filter (W j ·)).card=∑ i,b j i:=by simp [b,Tl]
 have c j:(Finset.univ.filter (W · j)).card=∑ i,b i j:=by simp [b,Tl]
 have k:((Sz:Finset (α×α)).filter (fun e=>W e.1 e.2)).card=∑ i,∑ j,b i j:=by
  rw [<-TJ (fun e:α×α=>b e.1 e.2)]
  simp [b,Tl]
 simp_rw [a,c]
 rw [SM,US (f:=fun j i=>b i j),k,two_mul]
lemma Ip{n:H}(c d:qZ3 n):
  (∑ v:Z n,Te ((c v:ℤ) - (d v:ℤ)))<=
   2*((Sz:Finset (Z n×Z n)).filter
    (fun e=>c e.1<c e.2∧d e.2<d e.1)).card:=by
 simp_rw [n9 c,n9 d]
 apply AC (fun i j=>c i<c j) (fun i j=>d i<d j)
  (fun i j=>c i<c j∧d j<d i)<;>intro i j
 all_goals by_cases h:i=j
 all_goals first | subst j;simp | have a:=c.injective.ne h;have b:=d.injective.ne h;grind
lemma KQ{n:H}(g:qZ3 n):
  ((Sz:Finset (Z n×Z n)).filter (fun e=>g e.1<g e.2∧e.2<e.1)).card<=
   ∑ v:Z n,Te ((g v:ℤ) - (v:ℤ)):=by
  let k (v : Z n) := Finset.Ioc (min v.val (g v).val) (max v.val (g v).val)
  let f (e : Z n × Z n) : Σ _ : Z n, H :=
    if e.1 <= g e.2 then ⟨e.2,e.1.val⟩ else ⟨e.1,(g e.2).val⟩
  have l : ((Sz : Finset (Z n × Z n)).filter
      (fun e => g e.1 < g e.2 ∧ e.2 < e.1)).card <= (Finset.univ.sigma k).card := by
    apply Ud f
    · intro ⟨j,i⟩ h
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
      dsimp only at a b
      by_cases c : j <= g i <;> simp [f,c,k] <;> omega
    · intro ⟨j,i⟩ h ⟨v,u⟩ h' eq
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨a',b'⟩ := (Finset.mem_filter.mp h').2
      dsimp only at a b a' b'
      have e := congrArg Sigma.fst eq
      have z := congrArg (fun p : Σ _ : Z n, H => p.2) eq
      by_cases c : j <= g i <;> by_cases d : v <= g u <;> simp only [f,c,d,if_true,if_false] at e z
      · exact Prod.ext (Ty z) e
      · subst v; omega
      · subst j; omega
      · exact Prod.ext e (g.injective (Ty z))
  apply l.trans_eq
  rw [Finset.card_sigma]
  apply Up rfl
  intro v _
  simp only [k,Nat.card_Ioc]
  omega
lemma KP{n:H}(c a:qZ3 n):
  ((Sz:Finset (Z n×Z n)).filter
   (fun e=>c e.1<c e.2∧a e.2<a e.1)).card<=
      ∑ v : Z n, Te ((c v : ℤ) - (a v : ℤ)) := by
  let b := a.symm.trans c
  calc _ = ((Sz : Finset (Z n × Z n)).filter (fun e => b e.1 < b e.2 ∧ e.2 < e.1)).card := by
         apply Uj (a.prodCongr a); rintro ⟨i,j⟩
         simp only [SY,SA,true_and]; simp [b]
    _<=_:=KQ b
    _=_:=by simpa [b] using UW a.symm (fun i=>Te ((c i:ℤ)-(a i:ℤ)))
lemma z3{α:Type}[Fintype α] (P Q R:α->Prop)
  [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h:∀ x,P x->Q x∨R x):
  (Finset.univ.filter P).card<=(Finset.univ.filter Q).card+(Finset.univ.filter R).card:=by
 classical
 apply (TD ?_).trans (Um _ _)
 intro x hx;simpa using h x (Finset.mem_filter.mp hx).2
lemma KO {n:H} {c:qZ2 n}
  (j:IsTournament ⟨n,c⟩) (d f:qZ3 n):
  ((Sz:Finset (Z n×Z n)).filter
   (fun e=>d e.1<d e.2∧f e.2<f e.1)).card<=
      cost c d + cost c f := by
  let B (e : Z n × Z n) := c e.2 e.1=true ∧ d e.1 < d e.2
  have g : (Finset.univ.filter B).card = cost c d := by
    apply Uj (Equiv.prodComm _ _); rintro ⟨u,v⟩; simp [B]
  rw [<-g]; unfold cost
  apply z3
  rintro ⟨u,v⟩ ⟨a,b⟩
  by_cases h : c u v=true
  · exact .inr ⟨h,b⟩
  · have i : u≠v := fun e => (ne_of_lt a) (congrArg d e)
    have k := j.2 u v i
    exact .inl ⟨by cases e : c v u <;> simp_all,a⟩
lemma GQ{n:H}(d:qZ2 n)
  (c f:qZ3 n):
  cost d f<=cost d c+
   ((Sz:Finset (Z n×Z n)).filter
    (fun e=>c e.1<c e.2∧f e.2<f e.1)).card:=by
 unfold cost;apply z3
 rintro⟨u,v⟩⟨a,b⟩
 have g:c v≠c u:=c.injective.ne fun e=>b.ne (congrArg f e)
 grind
lemma FC {n:H} {c:qZ2 n} (e:IsTournament ⟨n,c⟩)
  (d:qZ3 n):
  (∑ v:Z n,
   Te ((d v:ℤ) - ((Finset.univ.filter (fun u:Z n=>c u v=true)).card:ℤ)))<=
   2*cost c d:=by
 simp_rw [n9 d]
 conv_lhs=>enter [2,v];rw [show ∀ a b:ℤ,(a-b).natAbs=(b-a).natAbs by intros;omega]
 apply AC (fun i j=>c i j=true) (fun i j=>d i<d j)
  (fun i j=>c i j=true∧d j<d i)<;>intro i j
 all_goals by_cases h:i=j
 all_goals first | subst j;have f:c i i=false:=e.1 i;simp [f] | have a:=d.injective.ne h;have b:=e.2 i j h;grind
lemma FD{n:H}(a:Z n->ℤ) (b k:qZ3 n)
  (w:∀ u v:Z n,b u<b v->a u≤a v):
  (∑ v:Z n,Te ((b v:ℤ) - a v))<=
   ∑ v:Z n,Te ((k v:ℤ) - a v):=by
  let e (j : H) : ℤ := if h : j<n then if a (b.symm ⟨j,h⟩) <= j then 1 else -1 else 0
  let p (j : H) := ∑ t ∈ Tu j, e t
  let f (v : Z n) (j : H) : ℤ := ((j:ℤ)-a v).natAbs - p j
  have c j : p (j+1) = p j+e j := Ug ..
  have o {u v} (h : b u <= b v) : a u <= a v := by
    obtain h | h := lt_or_eq_of_le h
    · exact w _ _ h
    · rw [b.injective h]
  have m (g : H -> ℤ) {s t : H} (h : s ≤ t) (hg : ∀ j, s ≤ j -> j < t -> g j ≤ g (j+1)) : g s ≤ g t := by
    induction t,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (ih (fun x l r => hg x l (by omega))).trans (hg j hj (by omega))
  have q (v j : Z n) : f v (b v).val <= f v j.val := by
    rcases le_total (b v).val j.val with h | h
    · apply m _ h
      intro t lo hi
      have d : t<n := by omega
      have z := o (u:=v) (v:=b.symm ⟨t,d⟩) (by simpa using (show b v <= ⟨t,d⟩ from lo))
      simp only [f,c,e,dif_pos d,TU,Vh]
      split <;> omega
    · have z := m (fun t => -f v t) h (by
        intro t lo hi
        have d : t<n := by have := (b v).isLt; omega
        have z := o (u:=b.symm ⟨t,d⟩) (v:=v) (by simpa using (show (⟨t,d⟩ : Z n) <= b v from hi.le))
        simp only [f,c,e,dif_pos d,TU,Vh]
        split <;> omega)
      omega
  have z := SQ (s:=Sz) (fun i _ => q i (k i))
  dsimp only [f] at z
  rw [TH,TH,UW b (fun i : Z n => p i.val),
    UW k (fun i : Z n => p i.val),sub_le_sub_iff_right] at z
  exact_mod_cast z
lemma GJ {n:H} {a:qZ2 n}
  (e:IsTournament ⟨n,a⟩) (b c:qZ3 n)
  (g:∀ u v:Z n,b u < b v->
   (Finset.univ.filter (fun x:Z n=>a x u=true)).card<=
   (Finset.univ.filter (fun x:Z n=>a x v=true)).card):
  cost a b<=5*cost a c:=by
 let d:Z n->ℤ:=
  fun v=>((Finset.univ.filter (fun x:Z n=>a x v=true)).card:ℤ)
 have f:∀ u v:Z n,b u<b v->d u≤d v:=by
  intro u v huv
  dsimp only [d]
  exact_mod_cast g u v huv
 have k:(∑ v:Z n,Te ((c v:ℤ) - d v))<=2*cost a c:=
  FC e c
 have l:(∑ v:Z n,Te ((b v:ℤ) - d v))<=
   ∑ v:Z n,Te ((c v:ℤ) - d v):=
  FD d b c f
 have h:(∑ v:Z n,Te ((c v:ℤ) - (b v:ℤ)))<=
   (∑ v:Z n,Te ((c v:ℤ) - d v))+
   (∑ v:Z n,Te ((b v:ℤ) - d v)):=by
  rw [<-SM]
  refine SQ fun v _=>?_
  omega
 have j:=GQ a c b
 have i:=KP c b
 omega
lemma AP {m k : H} (c : k <= m)
  (b : qZ3 k) (a : Vn (Z (m - k))) :
  ∃ τ_cat:qZ3 m,
   (∀ i:Z m,∀ hi:i.val < k,(τ_cat i).val=(b ⟨i.val,hi⟩).val)∧
   (∀ i : Z m, ∀ hi : k ≤ i.val,
    (τ_cat i).val = k + (a ⟨i.val - k, by omega⟩).val) := by
  let e : (Z k ⊕ Z (m-k)) ≃ Z m := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨e.permCongr (b.sumCongr a), ?_, ?_⟩ <;> intro i hi
  · have h : i = e (.inl ⟨i.val, hi⟩) := Ty rfl
    conv_lhs => rw [Equiv.permCongr_apply, h, e.symm_apply_apply]
    rfl
  · let j : Z (m-k) := ⟨i.val-k, by omega⟩
    have h : i = e (.inr j) := Ty (show i.val = k+(i.val-k) by omega)
    change _ = k+(a j).val
    rw [Equiv.permCongr_apply, h, e.symm_apply_apply]
    rfl
lemma H3 {m k : H} (n : k <= m) (a : qZ3 m)
  (c : ∀ i : Z m, (a i).val < k ↔ i.val < k) :
  ∃ (qd : qZ3 k) (qe : Vn (Z (m - k))),
   (∀ i : Z m, ∀ hi : i.val < k, (a i).val = (qd ⟨i.val, hi⟩).val) ∧
   (∀ i : Z m, ∀ hi : k ≤ i.val,
    (a i).val=k+(qe ⟨i.val - k,by omega⟩).val):=by
 have g {d:H} (e:Z d->Z m) (he:TL e) (f:Z d->Z d)
   (h:∀ i,e (f i)=a (e i)):∃ p:qZ3 d,∀ i,e (p i)=a (e i):=by
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_,rfl⟩),h⟩
  exact fun i j hij=>he (a.injective (by rw [<-h,<-h,hij]))
 let L (i:Z k):Z m:=⟨i,lt_of_lt_of_le i.isLt n⟩
 let R (i:Z (m-k)):Z m:=⟨k+i.val,by have:=i.isLt;omega⟩
 have b i:k<=(a (R i)).val:=Uq (fun h=>
  (show ¬ (R i).val<k by dsimp [R];omega) ((c _).1 h))
 obtain⟨l,hl⟩:=g L (fun i j h=>Ty (congrArg (fun x:Z m=>x.val) h))
  (fun i=>⟨(a (L i)).val,(c _).2 i.isLt⟩) (fun _=>rfl)
 obtain⟨r,hr'⟩:=g R (fun i j h=>Ty (Nat.add_left_cancel (congrArg Uz h)))
  (fun i=>⟨(a (R i)).val-k,by have:=(a (R i)).isLt;have:=b i;omega⟩)
  (fun i=>Ty (UG (b i)))
 refine ⟨l,r,fun i hi=>(congrArg Uz (hl ⟨i.val,hi⟩)).symm,fun i hi=>?_⟩
 let j:Z (m-k):=⟨i.val-k,by omega⟩
 have h:R j=i:=Ty (UG hi)
 simpa only [h] using (congrArg Uz (hr' j)).symm
lemma qV {m k : H} (l : k <= m) (c : qZ2 m)
  (g : qZ3 k) (h : Vn (Z (m - k)))
  (b : qZ3 m)
  (r : ∀ i : Z m, ∀ hi : i.val < k, (b i).val = (g ⟨i.val, hi⟩).val)
  (o : ∀ i : Z m, ∀ hi : k ≤ i.val,
   (b i).val = k + (h ⟨i.val - k, by omega⟩).val) :
  cost c b =
   cost (fun i j : Z k => c ⟨i.val, lt_of_lt_of_le i.isLt l⟩
    ⟨j.val,lt_of_lt_of_le j.isLt l⟩) g+
   cost (fun i j:Z (m - k)=>c ⟨k+i.val,by omega⟩ ⟨k+j.val,by omega⟩) h+
   ((Sz:Finset (Z k×Z (m - k))).filter
    (fun p=>c ⟨k+p.2.val,by omega⟩
      ⟨p.1.val,lt_of_lt_of_le p.1.isLt l⟩=true)).card:=by
 let L (i:Z k):Z m:=⟨i,by have:=i.isLt;omega⟩
 let R (i:Z (m-k)):Z m:=⟨k+i.val,by have:=i.isLt;omega⟩
 have split (f:Z m->H):(∑ i,f i)=(∑ i,f (L i))+∑ i,f (R i):=by
  rw [<-Fin.sum_congr' f (show k+(m-k)=m by omega),Fin.sum_univ_add]
  rfl
 have e{α β:Type}[Fintype α] [Fintype β] (P:α×β->Prop) [DecidablePred P]:
   (Finset.univ.filter P).card=∑ i,∑ j,if P (i,j) then 1 else 0:=by
  calc _=∑ p:α×β,if P p then 1 else 0:=by simp [Tl]
     _=_:=TJ _
 have d i:(b (L i)).val=(g i).val:=r _ i.isLt
 have a i:(b (R i)).val=k+(h i).val:=by
  simpa [R] using o (R i) (show k<=k+i.val by omega)
 have q i j:b (L j) < b (L i)↔g j < g i:=by simp only [TB,d]
 have u i j:b (R j) < b (R i)↔h j < h i:=by simp only [TB,a,UB]
 have n i j:b (L i) < b (R j):=by
  rw [TB,d,a];have:=(g i).isLt;omega
 simp only [cost,e]
 rw [split]
 simp only [split (fun j=>_),q,u,n,not_lt_of_gt (n _ _),and_true,and_false,if_false,Finset.sum_const_zero,add_zero,SM]
 rw [US (s:=Sz (α:=Z (m-k))) (t:=Sz (α:=Z k))]
 ac_rfl
lemma GR {m k : H} (b : k <= m) (a : qZ2 m) :
  cost a 1=
   cost (fun i j:Z k=>a ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    ⟨j.val,lt_of_lt_of_le j.isLt b⟩) 1+
   cost (fun i j:Z (m - k)=>a ⟨k+i.val,by omega⟩ ⟨k+j.val,by omega⟩) 1+
   ((Sz:Finset (Z k×Z (m - k))).filter
    (fun p=>a ⟨k+p.2.val,by omega⟩
     ⟨p.1.val,lt_of_lt_of_le p.1.isLt b⟩=true)).card:=by
 refine qV b a 1 1 1 (fun i _=>rfl) (fun i hi=>?_)
 simp only [Equiv.Perm.one_apply,Fin.val_mk];omega
abbrev xV{n:H}(A:qZ2 n):=
 ∀ (u:Z n) (p:qZ3 n),
  (∀ x y,x≠u->y≠u->(p x<p y↔x<y))->cost A 1≤cost A p
lemma BU {n k : H} (e : k <= n) (A : qZ2 n) (f : xV A) :
    xV (fun i j : Z k => A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩) ∧
    xV (fun i j : Z (n-k) => A ⟨k+i.val,by omega⟩ ⟨k+j.val,by omega⟩) := by
  let L (i : Z k) : Z n := ⟨i.val,by omega⟩
  let R (i : Z (n-k)) : Z n := ⟨k+i.val,by omega⟩
  have a (u : Z n) (l : qZ3 k) (r : Vn (Z (n-k)))
      (lo : ∀ x y, L x ≠ u -> L y ≠ u -> (l x < l y ↔ x < y))
      (ro : ∀ x y, R x ≠ u -> R y ≠ u -> (r x < r y ↔ x < y)) :
      cost (fun i j => A (L i) (L j)) 1 + cost (fun i j => A (R i) (R j)) 1 <=
      cost (fun i j => A (L i) (L j)) l + cost (fun i j => A (R i) (R j)) r := by
    obtain ⟨p,pl,pr⟩ := AP e l r
    have b i : (p (L i)).val = (l i).val := pl _ i.isLt
    have c i : (p (R i)).val = k+(r i).val := by
      simpa [R] using pr (R i) (show k <= k+i.val by omega)
    have g (x : Z n) : (∃ i, x=L i) ∨ (∃ i, x=R i) := by
      by_cases d : x.val < k
      · exact .inl ⟨⟨x.val,d⟩,rfl⟩
      · exact .inr ⟨⟨x.val-k,by omega⟩, Ty (show x.val=k+(x.val-k) by omega)⟩
    have o := f u p (by
      intro x y d hy
      rcases g x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases g y with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact (show (p (L i)).val < (p (L j)).val ↔ _ by rw [b,b]; exact lo i j d hy)
      · simp only [TB,b,c,L,R]; have := i.isLt; have := (l i).isLt; omega
      · simp only [TB,b,c,L,R]; have := j.isLt; have := (l j).isLt; omega
      · change (p (R i)).val < (p (R j)).val ↔ k+i.val < k+j.val
        rw [c,c,UB,UB]
        exact ro i j d hy)
    have h₀ := qV e A 1 1 1 (fun _ _ => rfl) (fun i hi => by simp; omega)
    have h₁ := qV e A l r p pl pr
    dsimp only [L,R]
    omega
  constructor
  · intro u l o
    exact Nat.le_of_add_le_add_right (a (L u) l 1
      (fun i j hi hj => o i j (fun eq => hi (congrArg L eq)) (fun eq => hj (congrArg L eq)))
      (by simp))
  · intro u r o
    exact Nat.le_of_add_le_add_left (a (R u) 1 r (by simp)
      (fun i j hi hj => o i j (fun eq => hi (congrArg R eq)) (fun eq => hj (congrArg R eq))))
lemma Ky{n a m:H}(d:a+m<=n) (A:qZ2 n)
  (c:∀ (u:Z n) (π':qZ3 n),
   (∀ x y:Z n,x≠u->y≠u->(π' x<π' y↔x<y))->
   cost A 1<=cost A π'):
  let b:qZ2 m:=
   fun i j=>A ⟨a+i.val,by omega⟩ ⟨a+j.val,by omega⟩
  ∀ (u₀:Z m) (τ:qZ3 m),
   (∀ x y:Z m,x≠u₀->y≠u₀->(τ x<τ y↔x<y))->
   cost b 1<=cost b τ:=
 (BU (show m<=n-a by omega) _ (BU (show a<=n by omega) A c).2).1
lemma AQ{m:H}(d:qZ2 m)
  (a:Z m->ℤ) (f:TL a):
  ∃ b:qZ3 m,
   (∀ u v:Z m,b u<b v↔a u<a v)∧
   cost d b=
    ((Sz:Finset (Z m×Z m)).filter
     (fun e=>d e.1 e.2=true∧a e.2<a e.1)).card:=by
 let s:Finset ℤ:=Finset.univ.image a
 have i:s.card=m:=by
  rw [Finset.card_image_of_injective _ f,Finset.card_fin]
 let e₁:Z m ≃ s:=Equiv.ofBijective
  (fun u=>⟨a u,Finset.mem_image_of_mem a (SA u)⟩)
  ⟨fun u v h=>f (Subtype.ext_iff.mp h),fun⟨y,hy⟩=>by
   rcases Finset.mem_image.mp hy with⟨u,_,rfl⟩
   exact⟨u,rfl⟩⟩
 let c:s ≃o Z m:=(s.orderIsoOfFin i).symm
 let b:qZ3 m:=e₁.trans c.toEquiv
 have g:∀ u v:Z m,b u < b v↔a u < a v:=by
  intro u v
  change c (e₁ u) < c (e₁ v)↔a u < a v
  rw [OrderIso.lt_iff_lt]
  rfl
 refine⟨b,g,?_⟩
 unfold cost
 congr 1
 ext⟨u,v⟩
 simp only [SY,SA,true_and,g]
lemma GI{m:H}(c:qZ2 m)
  (d:Z m->ℤ) (k:∀ u:Z m,c u u=false):
  (((Sz:Finset (Z m×Z m)).filter
   (fun e=>c e.1 e.2=true∧d e.2<d e.1)).card:ℤ)=
   ∑ e∈(Sz:Finset (Z m×Z m)).filter (fun e=>e.1<e.2),
     ((if c e.1 e.2=true∧d e.2<d e.1 then (1:ℤ) else 0)+
      (if c e.2 e.1=true∧d e.1<d e.2 then (1:ℤ) else 0)):=by
 let f (e:Z m×Z m):ℤ:=if c e.1 e.2=true∧d e.2<d e.1 then 1 else 0
 let a (e:Z m×Z m):=if e.1<e.2 then f e else 0
 let b (e:Z m×Z m):=if e.1<e.2 then f e.swap else 0
 have g (e:Z m×Z m):f e=a e+b e.swap:=by
  obtain⟨i,j⟩:=e
  rcases lt_trichotomy i j with h|rfl|h
  · simp [a,b,h,not_lt_of_gt h]
  · simp [a,b,f]
  · simp [a,b,h,not_lt_of_gt h]
 calc _=∑ e,f e:=by simp [f,Tl]
    _=∑ e,(a e+b e.swap):=Up rfl fun e _=>g e
    _=_:=by
      rw [SM,show (∑ e:Z m×Z m,b e.swap)=∑ e,b e from UW (Equiv.prodComm _ _) b,
       SM,UY,UY]
      rfl
lemma Mo (au bu av bv c f12 f21:ℤ)
  (Q3:0<=f12∧f12<=1) (Q4:0<=f21∧f21<=1)
  (hd1:au≠av) (hd2:au≠bv) (hd3:bu≠av) (hd4:bu≠bv)
  (Bh:au≠c) (Bi:bu≠c) (Bj:av≠c) (Bk:bv≠c):
  let wV:Bool:=decide ((au<c∧c<bu)∨(bu<c∧c<au))
  let wW:Bool:=decide ((av<c∧c<bv)∨(bv<c∧c<av))
  let gu:ℤ:=if wV=true then bu else au
  let gv:ℤ:=if wW=true then bv else av
  let w (x y : ℤ) : ℤ := (if y < x then f12 else 0) + (if x < y then f21 else 0)
  let KB : Bool := decide (
   max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
   ¬(min au bu <= min av bv ∧ max av bv <= max au bu) ∧
   ¬(min av bv <= min au bu ∧ max au bu <= max av bv))
  let KC : Prop := KB = true ∧ (wV = true ∨ wW = true)
  w gu gv - w au av -
   (if wV = true then w bu bv - w au bv else 0) -
   (if wW = true then w bu bv - w bu av else 0) <=
   if KC then 4 else 0:=by
 intro cu cv gu gv w iX hit
 have b9 x y:0<=w x y∧w x y<=1:=by dsimp [w];split_ifs<;>omega
 have b₁:=b9 au av
 have b₂:=b9 au bv
 have b₃:=b9 bu av
 have b₄:=b9 bu bv
 have xd (h:¬iX=true):w au av+w bu bv=w au bv+w bu av:=by
  simp only [iX,decide_eq_true_eq] at h
  have geo:((au<av↔bu<av)∧(au<bv↔bu<bv))∨((au<av↔au<bv)∧(bu<av↔bu<bv)):=by omega
  have eqw{x y z t:ℤ}(xy:x≠y) (zt:z≠t) (e:x<y↔z<t):w x y=w z t:=by
   dsimp [w];split_ifs<;>omega
  rcases geo with⟨a,b⟩|⟨a,b⟩
  · rw [eqw hd1 hd3 a,eqw hd2 hd4 b];omega
  · rw [eqw hd1 hd2 a,eqw hd3 hd4 b]
 by_cases h:iX=true<;>by_cases u:cu=true<;>by_cases v:cv=true<;>
  simp [gu,gv,hit,h,u,v]<;>
  first | omega | have:=xd h;omega
lemma K2 {m : H} (c : H -> H)
  (n : c 0 = 0) (p : c m = 0)
  (w : ∀ j < m, (c j : ℤ) - c (j + 1) ≤ 2 ∧ (c (j + 1) : ℤ) - c j ≤ 2) :
  ∀ i ≤ m, (c i) ^ 2 ≤ 2 * ∑ j ∈ Tu m, c j := by
 let T (j:H):=∑ s∈Tu j,(c s+c (s+1))
 have k j:T (j+1)=T j+(c j+c (j+1)):=Ug ..
 have o j (hj:j < m):
   c (j+1)^2<=c j^2+2*(c j+c (j+1))∧c j^2<=c (j+1)^2+2*(c j+c (j+1)):=by
  obtain ⟨a,b⟩:=w j hj
  have u : c j <= c (j+1)+2 := by omega
  have v : c (j+1) <= c j+2 := by omega
  constructor <;> nlinarith [So (c j+c (j+1)) u,So (c j+c (j+1)) v]
 have g (j : H) (hj : j <= m) : c j^2 <= 2*T j := by
  induction j with
  | zero=>simp [n,T]
  | succ j ih=>
   have h:=ih (by omega)
   have e:=(o j (by omega)).1
   rw [k];omega
 have f (j d : H) (h : j+d <= m) : c j^2+2*T j <= c (j+d)^2+2*T (j+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
   have q:=ih (by omega)
   have e:=(o (j+d) (by omega)).2
   rw [Nat.add_succ,Nat.succ_eq_add_one,k];omega
 intro i hi
 have l:=g i hi
 have r:=f i (m-i) (by omega)
 rw [UG hi,p] at r
 have s:=Finset.sum_range_succ' c m
 rw [Ug,p,n] at s
 have t:T m=2*∑ j∈Tu m,c j:=by
  dsimp [T]
  rw [SM]
  omega
 rw [t] at r
 omega
lemma B4 {m : H} (a : 2 <= m) :
  m<=4*(Vo ((m+2)/3) ((2*m)/3)).card:=by
 rw [Nat.card_Icc]
 omega
lemma G3 {m : H} (M : 2 <= m) (b : Z m -> H -> Bool)
  (n : qZ2 m) (F C : H) (D : H -> ℤ)
  (I : ∀ u v,n u v=n v u)
  (G : ∀ u,((Finset.univ.filter fun v => n u v = true).card : ℝ) ≤ 2*Sv (2*(F:ℝ)))
  (Q : ∑ k ∈ Tu m, (Finset.univ.filter fun u => b u k = true).card = F)
  (q : F <= 4*C)
  (P : ∀ k∈Vo ((m+2)/3) (2*m/3), D k ≤ 4*
   ((((Sz : Finset (Z m × Z m)).filter fun e => e.1<e.2).filter fun e =>
    n e.1 e.2 = true ∧ (b e.1 k = true ∨ b e.2 k = true)).card:ℤ)) :
    ∃ k ∈ Vo ((m+2)/3) (2*m/3), (D k:ℝ) ≤ 400/(m:ℝ)*(C:ℝ)*Sv C := by
  let a (k : H) := (Finset.univ.filter fun u => b u k = true).card
  let r := (Sz : Finset (Z m × Z m)).filter fun e => e.1<e.2
  let l := Vo ((m+2)/3) (2*m/3)
  have t : m <= 4*l.card := B4 M
  have J : l.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k,hk_mem,g5⟩ := Finset.exists_min_image l a J
  let X := Finset.univ.filter fun u : Z m => b u k = true
  let N (u : Z m) := Finset.univ.filter fun v : Z m => n u v = true
  let B := r.filter fun e => n e.1 e.2 = true ∧ (b e.1 k = true ∨ b e.2 k = true)
  have f : B.card <= (X.sigma N).card := by
    let g (e : Z m × Z m) : Σ _ : Z m, Z m :=
      if b e.1 k then ⟨e.1,e.2⟩ else ⟨e.2,e.1⟩
    let o (s : Σ _ : Z m, Z m) := (min s.1 s.2,max s.1 s.2)
    have i (e) (he : e∈B) : o (g e)=e := by
      rcases e with ⟨u,v⟩
      have h : u<v := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      cases c : b u k <;> simp [o,g,c,min_eq_left h.le,max_eq_right h.le,min_eq_right h.le,max_eq_left h.le]
    apply Ud g
    · intro ⟨u,v⟩ h
      obtain ⟨z,w⟩ := (Finset.mem_filter.mp h).2
      dsimp only at z w
      cases c : b u k
      · have d : b v k = true := by simpa [c] using w
        have z' := (I v u).trans z
        simp [g,X,N,c,d,z']
      · simp [g,X,N,c,z]
    · exact fun x hx y hy e => (i x hx).symm.trans ((congrArg o e).trans (i y hy))
  have R : (B.card : ℝ) <= (a k : ℝ)*(2*Sv (2*(F:ℝ))) := by
    rw [Finset.card_sigma] at f
    calc
      _ <= ∑ u ∈ X, ((N u).card:ℝ) := by exact_mod_cast f
      _ <= ∑ _ ∈ X, (2*Sv (2*(F:ℝ))) := SQ fun u _ => G u
      _ = _ := by simp [X,a]
  have p : l.card*a k <= F := by
    calc
      _ = ∑ _ ∈ l, a k := by simp
      _ <= ∑ j ∈ l, a j := SQ g5
      _ <= ∑ j ∈ Tu m, a j := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        have := (Finset.mem_Icc.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      _ = F := Q
  have A : m*a k <= 4*F := by
    calc _ <= (4*l.card)*a k := So _ t
         _ <= _ := by rw [Ux]; exact SD 4 p
  let c : ℝ := C
  have T : (F:ℝ) <= 4*c := by dsimp [c]; exact_mod_cast q
  have S : 0 <= c := Tt _
  have hm' : 0 < m := by omega
  have L : 0 < (m:ℝ) := by exact_mod_cast hm'
  have U : Sv (2*(F:ℝ)) <= 3*Sv c := calc
    _ <= Sv (9*c) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)<=9)]; norm_num
  have O : 24*(a k:ℝ) <= 400/(m:ℝ)*c := by
    rw [div_mul_eq_mul_div,le_div_iff₀ L]
    have z : (m:ℝ)*(a k:ℝ) <= 4*(F:ℝ) := by exact_mod_cast A
    nlinarith
  have K : (D k:ℝ) <= 4*(B.card:ℝ) := by
    exact_mod_cast P k hk_mem
  have E : (D k:ℝ) <=
      (400/(m:ℝ))*c*Sv c := calc
    _ <= 4*((a k:ℝ)*(2*Sv (2*(F:ℝ)))) := K.trans (by gcongr)
    _ <= 4*((a k:ℝ)*(2*(3*Sv c))) := by gcongr
    _ = 24*(a k:ℝ)*Sv c := by ring
    _ <= _ := mul_le_mul_of_nonneg_right O (UL _)
  exact ⟨k,hk_mem,E⟩
lemma HZ {m : H} (hm : 2 <= m)
    {g : qZ2 m} (ht : IsTournament ⟨m, g⟩)
    (ru : ∀ (u : Z m) (τ : qZ3 m),
      (∀ x y : Z m, x ≠ u -> y ≠ u -> (τ x < τ y ↔ x < y)) ->
      cost g 1 <= cost g τ)
    (q : qZ3 m)
    (rq : (∑ u : Z m, Te ((u : ℤ) - (q u : ℤ))) <= 4 * cost g 1) :
    ∃ (k : H) (lv : qZ3 m),
      (m + 2) / 3 <= k ∧ k <= (2 * m) / 3 ∧
      (∀ u : Z m, (lv u).val < k ↔ u.val < k) ∧
      (cost g lv : ℝ) <= (cost g q : ℝ) +
        (400 / (m : ℝ)) * (cost g 1 : ℝ) * Sv (cost g 1) := by
  let l : Z m -> ℤ := fun u => 4 * (u.val : ℤ) + 3
  let o : Z m -> ℤ := fun u => 4 * ((q u).val : ℤ) + 2
  let r : Z m -> H -> Bool := fun u j =>
    decide ((o u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < l u) ∨
            (l u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < o u))
  have W : ∀ (u : Z m) (j : H),
      r u j = true ↔
        ((q u).val < j ∧ j <= u.val) ∨ (u.val < j ∧ j <= (q u).val) := by
    intro u j
    dsimp [r, l, o]
    rw [decide_eq_true_iff]
    omega
  let F : H := ∑ u : Z m, Te ((u : ℤ) - (q u : ℤ))
  let B : H -> H := fun j => (Finset.univ.filter (fun u : Z m => r u j = true)).card
  have B8 j (h : j=0 ∨ j=m) : B j=0 := by
    rw [show B j = _ from rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [W]; have := u.isLt; have := (q u).isLt; omega
  have ue : ∑ j ∈ Tu m, B j = F := by
    have col j : B j = ∑ u : Z m, if r u j then 1 else 0 := by simp [B,Tl]
    simp_rw [col]
    rw [US]
    apply Up rfl
    intro u _
    have L : (Tu m).filter (fun j => r u j = true) =
        Finset.Ioc (min u.val (q u).val) (max u.val (q u).val) := by
      ext j; simp only [SY,Finset.mem_range,W,Finset.mem_Ioc]
      have := u.isLt; have := (q u).isLt; omega
    rw [Tl,L,Nat.card_Ioc]
    change max u.val (q u).val - min u.val (q u).val = ((u.val:ℤ)-(q u).val).natAbs
    omega
  have Kg : ∀ j < m, (B j : ℤ) - B (j + 1) ≤ 2 ∧ (B (j + 1) : ℤ) - B j ≤ 2 := by
    intro j hj
    let N (t : H) := Finset.univ.filter (fun u => r u t = true)
    let E : Finset (Z m) := {⟨j,hj⟩,q.symm ⟨j,hj⟩}
    have iH u (D : u∉E) : u∈N j ↔ u∈N (j+1) := by
      have a : u.val ≠ j := fun e => D (by rw [show u=⟨j,hj⟩ from Ty e]; exact Finset.mem_insert_self _ _)
      have b : (q u).val ≠ j := fun e => D (by
        have he : u = q.symm ⟨j,hj⟩ := q.eq_symm_apply.mpr (Ty e)
        simp [E,he])
      simp only [N,SY,SA,true_and,W]; omega
    have z9 (S T : Finset (Z m)) (nr : ∀ u∉E, u∈S -> u∈T) : S.card ≤ T.card+2 := by
      have sub : S ⊆ T ∪ E := fun u D => by by_cases h : u∈E; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (nr u h D)
      have le := (TD sub).trans (Um _ _)
      have e : E.card <= 2 := Finset.card_le_two
      omega
    have a := z9 _ _ (fun u h => (iH u h).1)
    have b := z9 _ _ (fun u h => (iH u h).2)
    change ((N j).card:ℤ)-_ <= 2 ∧ ((N (j+1)).card:ℤ)-(N j).card <= 2
    change ((N j).card:ℤ)-(N (j+1)).card <= 2 ∧ _
    omega
  have By : ∀ i ≤ m, (B i : ℝ) ≤ Sv (2 * (F : ℝ)) := by
    intro i hi
    have J0 : (B i) ^ 2 <= 2 * F := by
      rw [<- ue]
      exact K2 B (B8 0 (.inl rfl)) (B8 m (.inr rfl)) Kg i hi
    have J1 : ((B i : ℝ)) ^ 2 <= 2 * (F : ℝ) := by exact_mod_cast J0
    exact Real.le_sqrt_of_sq_le J1
  let G : qZ2 m := fun u v =>
    decide (
      max (min (o u) (l u)) (min (o v) (l v)) <
        min (max (o u) (l u)) (max (o v) (l v)) ∧
      ¬(min (o u) (l u) <= min (o v) (l v) ∧
        max (o v) (l v) <= max (o u) (l u)) ∧
      ¬(min (o v) (l v) <= min (o u) (l u) ∧
        max (o u) (l u) <= max (o v) (l v)))
  have xv : ∀ u : Z m,
      ((Finset.univ.filter (fun v : Z m => G u v = true)).card : ℝ) <=
        2 * Sv (2 * (F : ℝ)) := by
    intro u
    let j₁ : H := u.val + 1
    let j₂ : H := (q u).val
    have R : Finset.univ.filter (fun v : Z m => G u v = true) ⊆
        Finset.univ.filter (fun v : Z m => r v j₁ = true) ∪
        Finset.univ.filter (fun v : Z m => r v j₂ = true) := by
      intro v hv
      simp only [SY, SA, true_and, G, decide_eq_true_iff,
        Finset.mem_union, r, l, o, j₁, j₂] at hv ⊢
      omega
    have M : (Finset.univ.filter (fun v => G u v=true)).card <= B j₁ + B j₂ :=
      (TD R).trans (Um _ _)
    have z : (((Finset.univ.filter (fun v => G u v=true)).card:ℝ)) <= B j₁ + (B j₂:ℝ) := by exact_mod_cast M
    linarith [By j₁ (by have := u.isLt; omega), By j₂ (by have := (q u).isLt; omega)]
  let j8 := Vo ((m + 2) / 3) ((2 * m) / 3)
  have Bc : m <= 4 * j8.card := B4 hm
  have Bd : j8.Nonempty := Finset.card_pos.mp (by omega)
  let A : H -> Z m -> ℤ := fun k u =>
    if r u k = true then l u else o u
  let w : (Z m -> ℤ) -> H := fun σ =>
    ((Sz : Finset (Z m × Z m)).filter
      (fun e => g e.1 e.2 = true ∧ σ e.2 < σ e.1)).card
  have zL (p : qZ3 m) (c : ℤ) : w (fun u => 4*((p u).val:ℤ)+c)=cost g p := by
    dsimp [w,cost]; congr 1; ext ⟨u,v⟩
    simp only [SY,SA,true_and,TB]
    constructor <;> rintro ⟨x,y⟩ <;> exact ⟨x,by omega⟩
  have Je : w l=cost g 1 := zL 1 3
  have Jg : w o=cost g q := zL q 2
  have AA {u v : Z m} (h : u≠v) : o u≠o v ∧ o u≠l v ∧
      l u≠o v ∧ l u≠l v := by
    have a : u.val≠v.val := fun e => h (Ty e)
    have b : (q u).val≠(q v).val := fun e => h (q.injective (Ty e))
    dsimp [o,l]; omega
  have V (u : Z m) (k : H) : o u≠4*(k:ℤ) ∧ l u≠4*(k:ℤ) := by dsimp [l,o]; omega
  have Q (P : Z m -> Prop) [DecidablePred P] : TL (fun u => if P u then o u else l u) := by
    intro u v L; by_contra n
    have h := AA n
    dsimp only at L; split_ifs at L <;> tauto
  let I (u v : Z m) := if v=u then o v else l v
  have JM (u : Z m) : w l <= w (I u) := by
    have xC : TL (I u) := Q (·=u)
    obtain ⟨τ, t8, hcost_τ⟩ := AQ g (I u) xC
    have JU : ∀ x y : Z m, x ≠ u -> y ≠ u -> (τ x < τ y ↔ x < y) := by
      intro x y hxu hyu
      rw [t8]
      dsimp [I, l]
      rw [if_neg hxu, if_neg hyu, TB]
      omega
    rw [Je]
    dsimp only [w]
    rw [<- hcost_τ]
    exact ru u τ JU
  let U := (Sz : Finset (Z m × Z m)).filter (fun e => e.1 < e.2)
  have xD : ∀ k ∈ j8,
      ((w (A k) : ℤ) - (w o : ℤ)) <=
        4 * ((U.filter (fun e =>
          G e.1 e.2 = true ∧ (r e.1 k = true ∨ r e.2 k = true))).card : ℤ) := by
    intro k hk
    let J : ℤ := ∑ u : Z m,
      if r u k = true then (w l : ℤ) - (w (I u) : ℤ) else 0
    have QX : J <= 0 := by
      refine Finset.sum_nonpos fun u _ => ?_
      split_ifs with hcr
      · have := JM u; omega
      · rfl
    let O (σ : Z m -> ℤ) (e : Z m × Z m) : ℤ :=
      (if g e.1 e.2 = true ∧ σ e.2 < σ e.1 then 1 else 0) +
      (if g e.2 e.1 = true ∧ σ e.1 < σ e.2 then 1 else 0)
    have Jz : ∀ u : Z m, g u u = false := ht.1
    have co (s) : (w s : ℤ)=∑ e∈U,O s e := GI g s Jz
    let d u e := if r u k then O l e-O (I u) e else 0
    have vg u : (if r u k then (w l:ℤ)-w (I u) else 0) = ∑ e∈U,d u e := by
      cases h : r u k <;> simp [d,h,co,TH]
    have I0 : J = ∑ e∈U,(d e.1 e+d e.2 e) := by
      dsimp only [J]; simp_rw [vg]; rw [US]
      refine Up rfl fun ⟨x,y⟩ hxy => ?_
      have ne : x≠y := ne_of_lt (show x < y from (Finset.mem_filter.mp hxy).2)
      rw [<-Finset.sum_pair (f:=fun t => d t (x,y)) ne]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ D
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at D
      have a : I u x=l x := if_neg (fun e => D.1 e.symm)
      have b : I u y=l y := if_neg (fun e => D.2 e.symm)
      cases h : r u k <;> simp [d,h,O,a,b]
    have Jm : (w (A k) : ℤ) - (w o : ℤ) - J <=
        ∑ e ∈ U,
          if G e.1 e.2 = true ∧ (r e.1 k = true ∨ r e.2 k = true) then 4 else 0 := by
      rw [co,co,I0,
          <- TH, <- TH]
      refine SQ fun ⟨u, v⟩ huv => ?_
      have hlt : u < v := (Finset.mem_filter.mp huv).2
      have hne : u ≠ v := ne_of_lt hlt
      obtain ⟨hd1,hd2,hd3,hd4⟩ := AA hne
      obtain ⟨Bh,Bi⟩ := V u k
      obtain ⟨Bj,Bk⟩ := V v k
      let C (b : Bool) : ℤ := if b then 1 else 0
      have qH b : 0 <= C b ∧ C b <= 1 := by cases b <;> decide
      have hp := Mo (o u) (l u) (o v) (l v) (4*(k:ℤ))
        (C (g u v)) (C (g v u)) (qH _) (qH _) hd1 hd2 hd3 hd4 Bh Bi Bj Bk
      have L (s) : O s (u,v) = (if s v < s u then C (g u v) else 0) +
          (if s u < s v then C (g v u) else 0) := by
        cases h : g u v <;> cases z : g v u <;> simp [O,h,z,C]
      rw [sub_add_eq_sub_sub]
      simp only [d,L,I,if_true,if_neg hne,if_neg hne.symm]
      exact hp
    rw [<-UY,Finset.sum_const, nsmul_eq_mul] at Jm
    linarith
  have Y (u v : Z m) : G u v = G v u := by
    dsimp [G]
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  obtain ⟨k,hk_mem,xB⟩ := G3 hm r G F (cost g 1)
    (fun k => (w (A k):ℤ)-w o) Y xv ue rq xD
  push_cast at xB
  have Jx : TL (A k) := by simpa only [A,ite_not] using Q (fun v => ¬r v k=true)
  obtain ⟨lv, hord_good, hcost_good⟩ := AQ g (A k) Jx
  rw [Finset.mem_Icc] at hk_mem
  refine ⟨k, lv, hk_mem.1, hk_mem.2, ?_, ?_⟩
  · have X : ∀ v : Z m, A k v < 4 * (k : ℤ) ↔ v.val < k := by
      intro v
      by_cases z : r v k=true
      · simp only [A,if_pos z,l]; omega
      · have h := mt (W v k).2 z
        simp only [A,if_neg z,o]; omega
    have JT : ∀ u : Z m,
        (lv u).val = (Finset.univ.filter (fun v : Z m => A k v < A k u)).card := by
      intro u
      simpa only [hord_good] using n9 lv u
    let K := Finset.univ.filter (fun v : Z m => v.val < k)
    have QV : K.card=k := by
      let i : Z m := ⟨k,by omega⟩
      have L : K = Finset.Iio i := by ext v; simp [K,i,TB]
      rw [L,Fin.card_Iio]
    intro u
    rw [JT u]
    by_cases D : u.val < k
    · have Kb : A k u < 4 * (k : ℤ) := (X u).mpr D
      have R : Finset.univ.filter (fun v : Z m => A k v < A k u) ⊆ K.erase u := by
        intro v hv
        rw [SY] at hv
        refine Finset.mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ hv.2, ?_⟩
        exact Finset.mem_filter.mpr ⟨SA _, (X v).mp (lt_trans hv.2 Kb)⟩
      have Kc : u ∈ K := Finset.mem_filter.mpr ⟨SA _, D⟩
      have hc1 := TD R
      have hc2 : (K.erase u).card + 1 = K.card := Finset.card_erase_add_one Kc
      omega
    · have Ka : 4 * (k : ℤ) <= A k u := not_lt.mp (mt (X u).mp D)
      have R : K ⊆ Finset.univ.filter (fun v : Z m => A k v < A k u) := by
        intro v hv
        have Kd : A k v < 4 * (k : ℤ) := (X v).mpr (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨SA _, lt_of_lt_of_le Kd Ka⟩
      have hc1 := TD R
      omega
  · rw [hcost_good]
    change (w (A k) : ℝ) <= _
    rw [<- Jg]
    linarith
lemma O8{x y:ℝ}
  (e:0<=x) (q:x<=1) (m:(1:ℝ)/3<=y) (n:y<=2/3):
  (4:ℝ)/3<=x*Sv x/y+(1 - x)*Sv (1 - x)/(1 - y):=by
 let a:ℝ:=Sv x
 let b:ℝ:=Sv (1 - x)
 have j:0<=a:=UL x
 have k:0<=b:=UL (1 - x)
 have g:a^2=x:=UT e
 have d:b^2=1 - x:=UT (by linarith)
 have l:a^2+b^2=1:=by linarith
 have h:0<y:=by linarith
 have i:0<1 - y:=by linarith
 have u:0<y*(1 - y):=mul_pos h i
 have c:x*Sv x=a^3:=
  calc x*Sv x=a^2*a:=by rw [g]
   _=a^3:=by ring
 have f:(1 - x)*Sv (1 - x)=b^3:=
  calc (1 - x)*Sv (1 - x)=b^2*b:=by rw [d]
   _=b^3:=by ring
 rw [c,f]
 have t:a*y+b*(1 - y)<=3/4:=by
  have w:(a*y+b*(1 - y))^2+(a*(1 - y) - b*y)^2=
    (a^2+b^2)*(y^2+(1 - y)^2):=by ring
  have B:y^2+(1 - y)^2<=(3/4:ℝ)^2:=by nlinarith
  have s:(a*y+b*(1 - y))^2<=(3/4:ℝ)^2:=by
   have r:0<=(a*(1 - y) - b*y)^2:=sq_nonneg _
   nlinarith
  have A:0<=a*y+b*(1 - y):=by positivity
  nlinarith
 let S:ℝ:=a^3/y+b^3/(1 - y)
 have v:0<=S:=by dsimp [S];positivity
 have D:1<=S*(a*y+b*(1 - y)):=by
  have p:S*(y*(1 - y))=a^3*(1 - y)+b^3*y:=by
   dsimp [S]
   field_simp [ne_of_gt h,ne_of_gt i]
  have o:(a^3*(1 - y)+b^3*y)*(a*y+b*(1 - y)) -
    y*(1 - y)*(a^2+b^2)^2=
    a*b*(a*(1 - y) - b*y)^2:=by ring
  have z:0<=a*b*(a*(1 - y) - b*y)^2:=by positivity
  rw [l,one_pow,mul_one] at o
  have C:y*(1 - y)<=(S*(y*(1 - y)))*(a*y+b*(1 - y)):=by
   rw [p]
   linarith
  nlinarith
 change (4:ℝ)/3<=S
 nlinarith
lemma O7{l r k z m:ℝ}(e:0<=l) (g:0<=r) (n:0<k)
  (o:0<z) (p:k+z=m) (h₁:m<=3*k) (h₂:3*k<=2*m):
    4/3*((l+r)*Sv (l+r)/m) <= l*Sv l/k + r*Sv r/z := by
  have f : 0 < m := by linarith
  rcases eq_or_lt_of_le (add_nonneg e g) with heq|h
  · have a : l=0 := by linarith
    have b : r=0 := by linarith
    simp [a,b]
  have j {q d : ℝ} (hq : 0 <= q) (hd : 0 < d) :
      (q/(l+r)*Sv (q/(l+r))/(d/m))*((l+r)*Sv (l+r)/m)=q*Sv q/d := by
    rw [Real.sqrt_div hq]
    field_simp [h.ne',f.ne',hd.ne',(Real.sqrt_pos.2 h).ne']
  have i := O8 (div_nonneg e h.le) ((div_le_one h).2 (by linarith))
    ((le_div_iff₀ f).2 (show 1/3*m <= k by linarith)) ((div_le_iff₀ f).2 (show k <= 2/3*m by linarith))
  have s : 1-l/(l+r)=r/(l+r) := by field_simp; ring
  have t : 1-k/m=z/m := by field_simp; linarith
  rw [s,t] at i
  have c := mul_le_mul_of_nonneg_right i (show 0 <= (l+r)*Sv (l+r)/m by positivity)
  conv at c => rhs; rw [add_mul,j e n,j g o]
  exact c
lemma N1{x y:ℝ}(b:0<=x) (h:x<=y):
  y*Sv y-x*Sv x<=2*Sv y*(y-x):=by
 let s:=Sv y
 let v:=Sv x
 have f:s^2=y:=UT (b.trans h)
 have e:v^2=x:=UT b
 have d : 0 <= s-v := sub_nonneg.2 (Real.sqrt_le_sqrt h)
 have c : 0 <= v := UL _
 have a : 0 <= s^2+s*v-v^2 := by nlinarith [mul_nonneg d (show 0 <= s+v by linarith),mul_nonneg c (show 0 <= s by linarith)]
 change y*s-x*v<=2*s*(y-x)
 rw [<-f,<-e]
 nlinarith [mul_nonneg d a]
lemma Qd {m k : H} {d a b c : ℝ}
  (w : 2 <= m) (p : (m + 2) / 3 <= k) (o : k <= (2 * m) / 3)
  (g : 0 < d) (e : 0 <= b) (f : 0 <= c) (i : b + c <= a)
  (u:a<=(d^2/(350*400^2))*(m:ℝ)^2):
  let r:H:=m - k
  ((7/8)*d*b - (1200/(k:ℝ))*b*Sv b)+
   ((7/8)*d*c - (1200/(r:ℝ))*c*Sv c)+
   (400/(m:ℝ))*a*Sv a<=(7/8)*d*a - (1200/(m:ℝ))*a*Sv a:=by
 intro r
 have M:0 < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 have l:=O7 e f (show (0:ℝ)<k by exact_mod_cast (show 0<k by omega))
  (show (0:ℝ)<r by exact_mod_cast (show 0<r by dsimp [r];omega))
  (show (k:ℝ)+r=m by exact_mod_cast (show k+r=m by dsimp [r];omega))
  (show (m:ℝ)<=3*k by exact_mod_cast (show m<=3*k by omega))
  (show 3*(k:ℝ)<=2*m by exact_mod_cast (show 3*k<=2*m by omega))
 let s:=Sv a
 have v:s^2=a:=UT ((add_nonneg e f).trans i)
 have h:4000*s<=d*m:=by
  have q:(4000*s)^2<=(d*m)^2:=by rw [mul_pow,v];nlinarith only [u,sq_nonneg (d*(m:ℝ))]
  nlinarith [mul_nonneg g.le M.le]
 have j:=N1 (add_nonneg e f) i
 have t:(1600/(m:ℝ))*(a*s-(b+c)*Sv (b+c))<=7/8*d*(a-(b+c)):=by
  rw [div_mul_eq_mul_div,div_le_iff₀ M]
  have n:3200*s<=7/8*d*m:=by nlinarith only [h,mul_nonneg g.le M.le]
  change a*s-_<=2*s*_ at j
  nlinarith only [j,mul_le_mul_of_nonneg_right n (sub_nonneg.2 i)]
 dsimp only [s] at t
 simp only [div_eq_mul_inv] at l t ⊢
 nlinarith only [l,t]
lemma Qc {m : H} {a c : ℝ}
  (l : 1 <= m) (e : 0 < a) (o : 0 <= c)
  (g : c <= 9 * (a ^ 2 / (350 * 400 ^ 2)) * (m : ℝ) ^ 2) :
  (1/4)*a*c<=(7/8)*a*c - (1200/(m:ℝ))*c*Sv c:=by
 have i:(0:ℝ)<(m:ℝ):=by exact_mod_cast l
 have h:Sv c<=3*(a/(18*400))*(m:ℝ):=by
  have j:(18*400:ℝ)^2<=350*400^2:=by norm_num
  have f:a^2/(350*400^2)<=(a/(18*400))^2:=by
   rw [div_pow]
   exact div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) j
  have b:c<=(3*(a/(18*400))*(m:ℝ))^2:=by
   have d:9*(a/(18*400))^2*(m:ℝ)^2=
     (3*(a/(18*400))*(m:ℝ))^2:=by ring
   rw [<-d]
   exact le_trans g
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num)) (sq_nonneg _))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,b⟩
 have n:(1200/(m:ℝ))*c*Sv c<=(1/2)*a*c:=by
  have k:(1200/(m:ℝ))*c*(3*(a/(18*400))*(m:ℝ))=(1/2)*a*c:=by
   field_simp [ne_of_gt i];ring
  rw [<-k]
  exact mul_le_mul_of_nonneg_left h (by positivity)
 have p:(1/4)*(a*c)<=(7/8)*(a*c) - (1/2)*(a*c):=by
  have:0<=a*c:=by positivity
  linarith
 linarith
lemma Ak{m:H}(f:m<=1) (b:qZ2 m)
  (a:qZ3 m):cost b a=0:=by
 unfold cost
 rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
 intro⟨u,v⟩_
 simp only [not_and]
 intro _ hlt
 have c:=(a u).isLt
 have d:=(a v).isLt
 have e:(a v).val<(a u).val:=hlt
 omega
lemma Kw {n : H} {A : qZ2 n}
    (L : IsTournament ⟨n, A⟩)
    (JH : ∀ (u : Z n) (π' : qZ3 n),
      (∀ x y : Z n, x ≠ u -> y ≠ u -> (π' x < π' y ↔ x < y)) ->
      cost A 1 <= cost A π')
    (D : Tolerance)
    (o : ∀ (a m : H), a + m ≤ n -> qZ3 m)
    (Jj : ∀ (a m : H) (ha : a + m ≤ n),
      let d : qZ2 m :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let r : ℚ := D.val / 5
      let q : ℚ := r ^ 2 / (350 * 400 ^ 2)
      let δ : ℚ := (r / 4) * q
      q * (m : ℚ) ^ 2 <= (cost d 1 : ℚ) ->
      ∀ mV : qZ3 m,
        (cost d (o a m ha) : ℚ) <= (cost d mV : ℚ) + δ * (m : ℚ) ^ 2)
    (nN : ∀ (a m : H) (ha : a + m ≤ n),
      let d : qZ2 m :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let r : ℚ := D.val / 5
      let q : ℚ := r ^ 2 / (350 * 400 ^ 2)
      (v : 2 <= m) -> (cost d 1 : ℚ) < q * (m : ℚ) ^ 2 ->
      ∀ (k : H), (m + 2) / 3 ≤ k -> (hk2 : k ≤ (2 * m) / 3) ->
        ∀ τ_cat : qZ3 m,
          (∀ (i : Z m) (hi : i.val < k),
            (τ_cat i).val = (o a k (by omega) ⟨i.val, hi⟩).val) ->
          (∀ (i : Z m) (hik : k ≤ i.val),
            (τ_cat i).val = k +
              (o (a + k) (m - k) (by omega) ⟨i.val - k, by omega⟩).val) ->
          cost d (o a m ha) <= cost d τ_cat)
    (C : qZ3 n) :
    (cost A (o 0 n (Si n).le) : ℝ) <=
      (cost A C : ℝ) + ((D.val / 5 : ℚ) : ℝ) * (cost A 1 : ℝ) := by
  let l : ℚ := D.val / 5
  let g : ℚ := l ^ 2 / (350 * 400 ^ 2)
  let δQ : ℚ := (l / 4) * g
  let r : ℝ := (l : ℝ)
  let q : ℝ := (g : ℝ)
  have Ro : (0 : ℚ) < D.val := D.property
  have Ke : 0 < l := by dsimp [l]; positivity
  have R : 0 < r := by dsimp [r]; exact_mod_cast Ke
  have F : q = r ^ 2 / (350 * 400 ^ 2) := by
    dsimp [q, g, r]; push_cast; norm_num
  have M : (fun i j : Z n => A ⟨0+i.val,by omega⟩ ⟨0+j.val,by omega⟩) = A := by simp
  have cA (a m : H) (ha : a+m<=n) (π : qZ3 m) :
      let S := fun i j : Z m => A ⟨a+i.val,by omega⟩ ⟨a+j.val,by omega⟩
      g*(m:ℚ)^2 <= cost S 1 ->
        (cost S (o a m ha):ℝ)-(cost S π:ℝ) <= (1/4)*r*(cost S 1:ℝ) := by
    intro S h
    have h₁ := Jj a m ha h π
    change (cost S (o a m ha):ℚ) <= cost S π + (l/4*g)*(m:ℚ)^2 at h₁
    have h₂ := mul_le_mul_of_nonneg_left h (show 0 <= l/4 by positivity)
    have z : (cost S (o a m ha):ℚ)-(cost S π:ℚ) <= 1/4*l*(cost S 1:ℚ) := by linarith
    have I : (((cost S (o a m ha):ℚ)-cost S π:ℚ):ℝ) <= ((1/4*l*(cost S 1:ℚ):ℚ):ℝ) := by exact_mod_cast z
    push_cast at I
    exact I
  have T (m c : H) (neg : ¬ g*(m:ℚ)^2<=c) : (c:ℝ)<=q*(m:ℝ)^2 := by
    have h : ((c:ℚ):ℝ) <= ((g*(m:ℚ)^2):ℚ) := by exact_mod_cast (lt_of_not_ge neg).le
    simpa only [q,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using h
  by_cases Q : n<=1
  · simp [Ak Q]
  have hn2 : 2 <= n := by omega
  by_cases f : g * (n : ℚ) ^ 2 <= (cost A 1 : ℚ)
  · have h := cA 0 n (Si n).le C
    dsimp only at h
    rw [M] at h
    have := h f
    change _ <= _ + r * _
    nlinarith [Tt (α:=ℝ) (cost A 1)]
  have J5 : ∀ m : H, 1 ≤ m -> ∀ a : H, ∀ ha : a + m ≤ n,
      let d : qZ2 m :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      (cost d 1 : ℝ) <= 9 * q * (m : ℝ) ^ 2 ->
      ∀ mV : qZ3 m,
        (cost d (o a m ha) : ℝ) - (cost d mV : ℝ) <=
          (7 / 8) * r * (cost d 1 : ℝ) -
            (1200 / (m : ℝ)) * (cost d 1 : ℝ) * Sv (cost d 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K a ha d hc_inv mV
      by_cases t : m <= 1
      · simp [Ak t]
      have v : 2 <= m := by omega
      by_cases e : g * (m : ℚ) ^ 2 <= (cost d 1 : ℚ)
      · have Q0 := cA a m ha mV e
        have Q6 := Qc K R (Tt (cost d 1))
          (by rwa [<- F])
        linarith
      · have JZ : (cost d 1 : ℚ) < g * (m : ℚ) ^ 2 := lt_of_not_ge e
        have Re := T m (cost d 1) e
        let N : Z m ↪ Z n :=
          ⟨fun i => ⟨a + i.val, by omega⟩, fun i j h => by
            simp only [Fin.mk.injEq] at h; exact Ty (by omega)⟩
        have W : IsTournament ⟨m, d⟩ := BJ L N
        have JI := Ky ha A JH
        obtain ⟨dZ, _, hstar_min⟩ :=
          Finset.exists_min_image (Sz : Finset (qZ3 m))
            (cost d) Finset.univ_nonempty
        have J4 : cost d dZ <= cost d mV :=
          hstar_min mV (SA _)
        have Rh : cost d dZ <= cost d 1 :=
          hstar_min 1 (SA _)
        have rq : (∑ u : Z m, Te ((u : ℤ) - (dZ u : ℤ))) <= 4 * cost d 1 := by
          have a := Ip (1 : qZ3 m) dZ
          have b := KO W 1 dZ
          simp only [Equiv.Perm.one_apply] at a b
          omega
        obtain ⟨k, lv, hk1, hk2, ua, hgood_cost⟩ :=
          HZ v W JI dZ rq
        have B : k <= m := by omega
        obtain ⟨qd, qe, hgoodL, hgoodR⟩ := H3 B lv ua
        let J := o a k (by omega)
        let G := o (a + k) (m - k) (by omega)
        obtain ⟨τ_cat, hcatL, hcatR⟩ := AP B J G
        have Jn : cost d (o a m ha) <= cost d τ_cat :=
          nN a m ha v JZ k hk1 hk2 τ_cat hcatL hcatR
        let w : qZ2 k :=
          fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
        let s : Z (m - k) -> Z (m - k) -> Bool :=
          fun i j => A ⟨(a + k) + i.val, by omega⟩ ⟨(a + k) + j.val, by omega⟩
        have J6 :
            (fun i j : Z k => d ⟨i.val, lt_of_lt_of_le i.isLt B⟩
              ⟨j.val, lt_of_lt_of_le j.isLt B⟩) = w := rfl
        have J7 :
            (fun i j : Z (m-k) => d ⟨k+i.val,by omega⟩ ⟨k+j.val,by omega⟩)=s := by
          simp [d,s,SH]
        have Y := qV B d qd qe lv hgoodL hgoodR
        have Bf := qV B d J G τ_cat hcatL hcatR
        have Jf := GR B d
        rw [J6, J7] at Y Bf Jf
        have Q1 :
            (cost d (o a m ha) : ℝ) - (cost d lv : ℝ) <=
              ((cost w J : ℝ) - (cost w qd : ℝ)) +
              ((cost s G : ℝ) - (cost s qe : ℝ)) := by
          have X := congrArg (fun z : H => (z:ℝ)) Y
          have V := congrArg (fun z : H => (z:ℝ)) Bf
          push_cast at X V
          linarith only [X,V,(show (cost d (o a m ha):ℝ)<=cost d τ_cat by exact_mod_cast Jn)]
        have Jb : cost w 1 + cost s 1 <= cost d 1 := by omega
        have U (p z : H) (hp : m <= 3*p) (I : z <= cost d 1) : (z:ℝ) <= 9*q*(p:ℝ)^2 := by
          have hm' : (m:ℝ) <= 3*(p:ℝ) := by exact_mod_cast hp
          have hz' : (z:ℝ) <= (cost d 1:ℝ) := by exact_mod_cast I
          have E : 0 <= q := by rw [F]; positivity
          have sq : (m:ℝ)^2 <= (3*(p:ℝ))^2 := by gcongr
          nlinarith [mul_le_mul_of_nonneg_left sq E]
        have I7 := U k (cost w 1) (by omega) (by omega)
        have I8 := U (m-k) (cost s 1) (by omega) (by omega)
        have P := ih k (by omega) (by omega) a (by omega) I7 qd
        have O := ih (m-k) (by omega) (by omega) (a+k) (by omega) I8 qe
        change (cost w J:ℝ)-cost w qd <= _ at P
        change (cost s G:ℝ)-cost s qe <= _ at O
        have Jc : (cost w 1:ℝ)+(cost s 1:ℝ) <= cost d 1 := by exact_mod_cast Jb
        have Ra := Qd v hk1 hk2 R
          (Tt _) (Tt _) Jc (by rwa [<- F])
        have Ri : (cost d dZ : ℝ) <= (cost d mV : ℝ) := by
          exact_mod_cast J4
        linarith
  have JV : (cost A 1 : ℝ) <= 9 * q * (n : ℝ) ^ 2 := by
    have h := T n (cost A 1) f
    have E : 0 <= q*(n:ℝ)^2 := by rw [F]; positivity
    linarith
  have JL := J5 n (by omega) 0 (Si n).le
    (by rw [M]; exact JV) C
  rw [M] at JL
  have Rk : 0 <= (1200 / (n : ℝ)) * (cost A 1 : ℝ) * Sv (cost A 1) := by positivity
  have Rp : (7 / 8) * r * (cost A 1 : ℝ) <= r * (cost A 1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Tt _)
  linarith
end OMA.oz
end
section
namespace bV
open Equiv
def er{n:H}(a:qZ3 n) (u k:Z n):qZ3 n:=
 match n with
 | 0=>a
 | _+1=>a.trans ((finSuccEquiv' (a u)).trans (finSuccEquiv' k).symm)
def sV{n:H}(b a:qZ3 n) (u:Z n):Prop:=
 ∀ x y:Z n,x≠u->y≠u->(a x<a y↔b x<b y)
lemma Nz{n:H}(b a:qZ3 n) (u:Z n)
  (h:sV b a u):a=er b u (a u):=by
 cases n with
 | zero=>exact Ta u
  | succ n =>
    let d (i : Z n) := b.symm ((b u).succAbove i)
    have m (i : Z n) : b (d i) = (b u).succAbove i := b.apply_symm_apply _
    have k (i : Z n) : d i ≠ u := by
      intro e
      exact Fin.succAbove_ne (b u) i ((m i).symm.trans (congrArg b e))
    let f (i : Z n) := a (d i)
    have o : StrictMono f := by
      intro i j hij
      apply (h _ _ (k i) (k j)).2
      simpa only [m] using (Fin.strictMono_succAbove (b u) hij)
    have t : Set.range f = Set.range (a u).succAbove := by
      rw [Fin.range_succAbove]
      ext v
      change (∃ i, f i = v) ↔ v ≠ a u
      constructor
      · rintro ⟨i, rfl⟩ c
        exact k i (a.injective c)
      · intro r
        have q : a.symm v ≠ u := by
          intro c
          exact r ((a.apply_symm_apply v).symm.trans (congrArg a c))
        obtain ⟨i, hi⟩ := Tz (b.injective.ne q)
        exact ⟨i, by simp [f, d, hi]⟩
    have l := (o.range_inj (Fin.strictMono_succAbove (a u))).mp t
    ext x
    by_cases p : x = u
    · subst x
      simp [er]
    · obtain ⟨i, hi⟩ := Tz (b.injective.ne p)
      have g : x = d i := by simp [d, hi]
      have s : a x = (a u).succAbove i := g ▸ congrFun l i
      simpa [er, <- hi] using congrArg Uz s
end bV
namespace bV
open Equiv
lemma NB{n:H}(a:qZ3 n) (u k:Z n):
  sV a (er a u k) u:=by
 cases n with
 | zero=>exact Ta u
 | succ n=>
  intro x y hx hy
  obtain⟨i,hi⟩:=Tz (a.injective.ne hx)
  obtain⟨j,hj⟩:=Tz (a.injective.ne hy)
  simp [er,<-hi,<-hj]
def fW{n:H}(a:qZ3 n):List (qZ3 n):=
 ((Sr n)×ˢ (Sr n)).map fun (u,k)=>er a u k
lemma Lw{n:H}(b a:qZ3 n):
  a∈fW b↔∃ u,sV b a u:=by
  constructor
  · rintro h
    obtain ⟨⟨u,k⟩, _, h⟩ := List.mem_map.mp h
    exact ⟨u, h ▸ NB b u k⟩
  · rintro ⟨u, hu⟩
    change a ∈ List.map _ _
    apply List.mem_map.mpr
    exact ⟨(u, a u), by simp, (Nz b a u hu).symm⟩
def gN{n:H}(a:qZ3 n->H) (b:qZ3 n):=
 (fW b).find? fun σ=>decide (a σ<a b)
def dX{n:H}(a:qZ3 n->H):H->qZ3 n->qZ3 n
 | 0,π=>π
 | k+1,π=>match gN a π with
  | none=>π
  | some σ=>dX a k σ
lemma Ox{n:H}(a:qZ3 n->H) (c:H)
  (b:qZ3 n) (f:a b<=c):
  a (dX a c b)<=a b∧
  ∀ (u:Z n) (σ:qZ3 n),sV (dX a c b) σ u->
    a (dX a c b)<=a σ:=by
 induction c generalizing b with
 | zero=>
  simp only [dX]
  exact⟨le_rfl,fun _ _ _=>f.trans (TX _)⟩
 | succ c ih=>
  cases h:gN a b with
  | none=>
   simp only [dX,h]
   refine⟨le_rfl,?_⟩
   intro u σ ho
   have i:=(Lw b σ).mpr ⟨u,ho⟩
   have e:=List.find?_eq_none.mp h σ i
   simpa using e
  | some σ=>
   have g:decide (a σ<a b)=true:=
    List.find?_some (p:=fun τ=>decide (a τ<a b)) h
   have d:a σ<a b:=of_decide_eq_true g
   obtain⟨hle,g5⟩:=ih σ (by omega)
   simpa only [dX,h] using And.intro (hle.trans d.le) g5
end bV
namespace bV
open Equiv
def key{n:H}(w:Z n->H):Z n ↪ H×ₗ Z n where
 toFun v:=toLex (w v,v)
 inj' _ _ h:=congrArg (fun x=>(ofLex x).2) h
def nU{n:H}(w:Z n->H):=Finset.univ.map (key w)
lemma tw{n:H}(w:Z n->H):(nU w).card=n:=by
 simp [nU]
def nT{n:H}(w:Z n->H):Z n ≃ ↥(nU w) where
 toFun v:=⟨key w v,Finset.mem_map.mpr ⟨v,SA _,rfl⟩⟩
 invFun x:=(ofLex x.val).2
 left_inv _:=rfl
 right_inv:=by
  rintro⟨x,hx⟩
  obtain⟨v,_,rfl⟩:=Finset.mem_map.mp hx
  rfl
def lj{n:H}(w:Z n->H):qZ3 n:=
 (nT w).trans ((nU w).orderIsoOfFin (tw w)).symm.toEquiv
lemma M9{n:H}(w:Z n->H) (u v:Z n)
  (h:lj w u<lj w v):w u<=w v:=by
 let e:=(nU w).orderIsoOfFin (tw w)
 have a:=e.strictMono h
 change e (e.symm (nT w u))<e (e.symm (nT w v)) at a
 simp only [OrderIso.apply_symm_apply] at a
 change toLex (w u,u)<toLex (w v,v) at a
 exact (Prod.Lex.toLex_lt_toLex.mp a).elim le_of_lt (fun h'=>h'.1.le)
end bV
namespace bV
open Equiv OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
def nQ{n:H}(a:qZ2 n) (v:Z n):=
 (Finset.univ.filter fun u:Z n=>a u v=true).card
lemma lL{n:H}(a:qZ2 n) (b:qZ3 n):
  cost a b<=n*n:=by
 unfold cost
 simpa using Finset.card_filter_le (s:=(Sz:Finset (Z n×Z n)))
  (fun e=>a e.1 e.2=true∧b e.2<b e.1)
def jS (aY:Input):qZ3 aY.1:=
 dX (cost aY.2) (aY.1*aY.1) (lj (nQ aY.2))
def iB (aY:Input):qZ5:=St fun v=>((jS aY) v).val
lemma MP (aY:Input):
  ∃ π_loc d9:qZ3 aY.1,
   iB aY=St (fun v:Z aY.1=>(π_loc v).val)∧
   cost aY.2 π_loc<=cost aY.2 d9∧
   (∀ u v:Z aY.1,d9 u<d9 v->nQ aY.2 u≤nQ aY.2 v)∧
   ∀ (u:Z aY.1) (π':qZ3 aY.1),
    (∀ x y:Z aY.1,x≠u->y≠u->(π' x<π' y↔π_loc x<π_loc y))->
     cost aY.2 π_loc<=cost aY.2 π':=by
 let a:=lj (nQ aY.2)
 have h:=Ox (cost aY.2) (aY.1*aY.1) a (lL _ _)
 exact⟨jS aY,a,rfl,h.1,M9 _,h.2⟩
end bV
end
section
namespace sW
open cS
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.oz
def n8 (a:Tolerance):ℚ:=
 ((a.val/5)/4)*((a.val/5)^2/(350*400^2))
lemma Cu (a:Tolerance):0<n8 a:=by
 have h:=a.property
 unfold n8
 positivity
end sW
end
section
namespace ch
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open Computability
def aB{n:H}(a:qZ3 n):qZ5:=
 St fun v=>(a v).val
lemma Cd (n:H):St (fun v:Z n=>v.val)=Sx n:=by
 apply Tm (by simp)
 simp
lemma HM{n:H}(a:qZ3 n):
  (aB a).Perm (Sx n):=by
 rw [<-Cd]
 exact a.ofFn_comp_perm Uz
def fM{n:H}(a:qZ2 n):List Γ':=
 (St fun u:Z n=>St fun v:Z n=>Γ'.bit (a u v)).flatten
lemma IF{α:Type*}{m n:H}(f:Z m->Z n->α)
  (u:Z m) (v:Z n):
  (St (fun i=>St (f i))).flatten[u.val*n+v.val]?=Y (f u v):=by
 induction m with
 | zero=>exact u.elim0
  | succ m ih =>
    refine Uh ?_ (fun i => ?_) u
    · simp only [List.ofFn_succ, To, Fin.val_zero, UI, Si]
      rw [List.getElem?_append_left (by simp)]
      simp [v.isLt]
    · simp only [List.ofFn_succ, To, Fin.val_succ, SF]
      rw [List.getElem?_append_right (by simp; omega), TI,
        show i.val*n+n+v.val-n = i.val*n+v.val by omega]
      exact ih (fun j => f j.succ) i
def gI (n:H) (a:List Γ') (u v:H):Bool:=
 decide (a[u*n+v]?=Y (.bit true))
lemma nt{n:H}(a:qZ2 n) (u v:Z n):
  gI n (fM a) u v=a u v:=by
 unfold gI fM
 rw [IF (fun i j=>Γ'.bit (a i j)) u v]
 cases a u v<;>rfl
def bS (a:qZ5) (v:H):H:=a[v]?.getD 0
lemma se{n:H}(a:qZ3 n) (u:Z n):
 bS (aB a) u.val=(a u).val:=by simp [bS,aB,u.isLt]
def jH (first a:qZ5):qZ5:=first.map (bS a)
lemma Gp{n:H}(b a:qZ3 n):
  jH (aB b) (aB a)=aB (b.trans a):=by
 change (St (fun v=>(b v).val)).map (bS (aB a))=_
 rw [Uk]
 exact congrArg St (funext fun v=>se a (b v))
lemma Ki{n:H}(b:qZ3 n) (v:Z n):
  (aB b).idxOf v.val=(b.symm v).val:=by
 have a:=(HM b).nodup_iff.mpr List.nodup_range
 simpa [aB] using a.idxOf_getElem (b.symm v).val (by simp [aB])
def ja (n:H) (b:List Γ') (a:qZ5):H:=
 ((Sx n).map fun u=>((Sx n).map fun v=>
  if gI n b u v=true∧bS a v<bS a u then 1 else 0).sum).sum
lemma Po (n:H) (f:H->H):
  ((Sx n).map f).sum=∑ i:Z n,f i.val:=by
 rw [<-Cd,Uk,UZ]
 rfl
lemma xU{n:H}(a:qZ2 n) (b:qZ3 n):
  ja n (fM a) (aB b)=cost a b:=by
 unfold ja cost
 simp only [Po,nt,se]
 calc
  _=∑ e:Z n×Z n,if a e.1 e.2=true∧b e.2<b e.1 then (1:H) else 0:=
   (TJ _).symm
  _=_:=Tl (R:=H) _ _
end ch
end
section
namespace b0
open Computability bJ ch
open bP cS
lemma Nu (a:qZ5):(al a).length=a.sum+a.length:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [ih];omega
lemma jZ (a:qZ5) (c:H) (b:∀ x∈a,x < c):
  (al a).length<=a.length*c:=by
 induction a with
 | nil=>simp
 | cons x a ih=>
  have d:=b x (by simp)
  have e:=ih (fun y hy=>b y (by simp [hy]))
  simp only [jk,Su,k5,Sl]
  nlinarith
lemma eC{n:H}(p:qZ3 n):
  (al (aB p)).length<=n^2:=by
 have h:=jZ (aB p) n (by
  intro x hx
  rw [aB,Va] at hx
  obtain⟨v,rfl⟩:=hx
  exact (p v).isLt)
 simpa [aB,pow_two] using h
def fa{m:H}(a:H) (p:a3 m):List Γ':=
 a0 m++a0 a++al (aB p)
lemma Fx{n m:H}(a:H) (p:a3 m) (d:m<=n) (b:a<=n):
  (fa a p).length<=(n+2)^2:=by
 have c:=eC p
 simp only [fa,Su,k5]
 nlinarith
def kC (r:Σ m:H,List (a3 m)):List Γ':=
 (St fun a:Z r.2.length=>fa a.val r.2[a.val]).flatten
lemma CT (n:H) (r:Σ m:H,List (a3 m))
  (b:r.1<=n) (c:r.2.length<=n+1):
  (kC r).length<=r.2.length*(n+2)^2:=by
 unfold kC
 simp only [List.length_flatten,Uk,Ut,UZ]
 calc
  _<=∑ _a:Z r.2.length,(n+2)^2:=by
   apply SQ
   intro a _
   exact Fx a.val _ b (by have:=a.isLt;omega)
  _=_:=by simp
def cC (a:c2):List Γ':=a.flatMap kC
lemma Dv (n:H) (a:c2)
  (b:∀ r∈a,r.1≤n∧r.2.length≤n+1):
  (cC a).length<=k3 a*(n+2)^2:=by
 induction a with
 | nil=>simp [cC,k3]
 | cons r cB ih=>
  have c:=b r (by simp)
  have first:=CT n r c.1 c.2
  have d:=ih (fun x hx=>b x (by simp [hx]))
  simpa [cC,k3,Us] using SJ first d
lemma zX{n:H}(A:bx n) (c:e3 n) (a:H)
  (b:a<=n+1):
  ∀ r∈dk A c a b,r.1≤n∧r.2.length≤n+1:=by
 induction a with
 | zero=>simp [dk]
 | succ d ih=>
    intro r hr
    simp only [dk, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [lV, TI]
      omega
    · exact ih (by omega) r hr
lemma A6{n:H}(A:bx n) (a:e3 n):
  (cC (dk A a (n+1) le_rfl)).length<=(n+2)^4:=by
 have h:=Dv n _ (zX A a (n+1) le_rfl)
 rw [Ix] at h
 have b:(n+2).choose 2<=(n+2)^2:=by
  rw [UP]
  calc
   _<=(n+2)*(n+2-1):=Vj _ _
   _<=(n+2)*(n+2):=SD _ (Nat.sub_le _ _)
   _=_:=(pow_two (n+2)).symm
 calc
  _<=(n+2).choose 2*(n+2)^2:=h
  _<=(n+2)^2*(n+2)^2:=So _ b
  _=_:=by ring
end b0
end
section
namespace et
open Computability Turing
open a7 (ay aQ af aL an)
open bf (cfg AddPorts)
open bJ (a0 al)
open b3 (next bI)
open cy (fK gz pv gM)
variable{K L:Type}[DecidableEq K]
def pZ (src dst:K) (a bT:L):ay K L:=
 .pop src (fun _ s=>decide (s=Y .comma)) (.branch id (an bT)
  (.push dst (fun _=>aL) (an a)))
lemma yS (M:L->ay K L){src dst:K}(hne:src≠dst) (e bT:L)
  (f:M e=pZ src dst e bT) (d:qZ1 K)
  (x a:H) (c:H0):
  (next (Sc M))^[x+1]
   (Y (cfg e (bI d src dst (a0 x++c) (af a))))=
   Y (cfg bT (bI d src dst c (af (a+x)))):=by
 let q:=fun (l:L) xs n=>Y (cfg l (bI d src dst xs (af n)))
 have h (xs:H0) (b:H):next (Sc M) (q e (aL::xs) b)=q e xs (b+1):=by
  simp [q,next,cfg,Sc,f,pZ,Sd,an,fK,
   gz d hne,gM d hne,af,Sg]
 have g (b:H):next (Sc M) (q e (.comma::c) b)=q bT c b:=by
  simp [q,next,cfg,Sc,f,pZ,Sd,an,fK]
 change (next (Sc M))^[x+1] (q e (a0 x++c) a)=q bT c (a+x)
 induction x generalizing a with
 | zero=>simpa [a0,af] using g a
 | succ x ih=>
  have i:a0 (x+1)++c=aL::(a0 x++c):=by simp [a0,af,Sg]
  rw [i,Se,h,ih,show a+1+x=a+(x+1) by omega]
def t5 (p:AddPorts K) (a bT:L):ay K L:=
 .pop p.src (fun _ s=>s.isSome) (.branch id (an a) (an bT))
def bA (a:Bool) (p:AddPorts K) (s:aQ) (l:L):ay K L:=
 if a then .push p.tmp (fun _=>s) (an l) else an l
def uP (a:Bool) (p:AddPorts K) (c b:L):ay K L:=
 .pop p.dst (fun _ s=>decide (s=Y .comma)) (.branch id
  (bA a p .comma b) (bA a p aL c))
def aU (a:Bool) (c b:H0):=if a then c.reverse++b else b
lemma Mv (M:L->ay K L) (p:AddPorts K) (f:Bool) (h g bT:L)
  (m:M h=t5 p g bT) (k:M g=uP f p g h)
  (e:qZ1 K) (c:qZ5) (a d:H0):
  (next (Sc M))^[c.length+1+(al c).length]
   (Y (cfg h (p.aq e (af c.length) (al c++a) d)))=
   Y (cfg bT (p.aq e [] a (aU f (al c) d))):=by
 let q:=fun (l:L) n w b=>Y (cfg l (p.aq e (af n) w b))
 have v (n:H) (s b:H0):next (Sc M) (q h (n+1) s b)=q g n s b:=by
  simp [q,next,cfg,Sc,m,t5,Sd,an,af,Sg]
 have o (s b:H0):next (Sc M) (q h 0 s b)=q bT 0 s b:=by
  simp [q,next,cfg,Sc,m,t5,Sd,an,af]
 have j (n:H) (s b:H0):next (Sc M) (q g n (aL::s) b)=
   q g n s (aU f [aL] b):=by
  cases f<;>simp [q,next,cfg,Sc,k,uP,bA,Sd,an,aU]
 have i (n:H) (s b:H0):next (Sc M) (q g n (.comma::s) b)=
   q h n s (aU f [.comma] b):=by
  cases f<;>simp [q,next,cfg,Sc,k,uP,bA,Sd,an,aU]
 have u (x n:H) (s b:H0):
   (next (Sc M))^[x+1] (q g n (a0 x++s) b)=
    q h n s (aU f (a0 x) b):=by
  induction x generalizing b with
  | zero=>simpa [a0,af] using i n s b
  | succ x ih=>
   have r:a0 (x+1)=aL::a0 x:=by simp [a0,af,Sg]
   rw [r,TZ,Se,j,ih]
   cases f<;>simp [aU,Ul,Sh]
 change (next (Sc M))^[c.length+1+(al c).length]
  (q h c.length (al c++a) d)=q bT 0 a (aU f (al c) d)
 induction c generalizing d with
 | nil=>simpa [aU] using o a d
 | cons x c ih=>
  have t:(x::c).length+1+(al (x::c)).length=
    (c.length+1+(al c).length)+((x+1)+1):=by simp;omega
  rw [t,Sf,Se (next (Sc M)) (x+1),
   Sl,v,bJ.jk,Sh,u,ih]
  cases f<;>simp [aU,Tp,Sh]
def bB (src dst:K) (a bT:L):ay K L:=
 ck.c6 src (an bT) fun s=>.push dst (fun _=>s) (an a)
lemma ks (M:L->ay K L){src dst:K}(hne:src≠dst) (f bT:L)
  (h:M f=bB src dst f bT) (a:qZ1 K) (e c:H0):
  (next (Sc M))^[e.length+1] (Y (cfg f (bI a src dst e c)))=
   Y (cfg bT (bI a src dst [] (e.reverse++c))):=by
 let q:=fun (l:L) s d=>Y (cfg l (bI a src dst s d))
 have g (s:aQ) (ss bs:H0):
   next (Sc M) (q f (s::ss) bs)=q f ss (s::bs):=by
  cases s with
  | bit b=>cases b<;>simp [q,next,cfg,Sc,h,bB,ck.c6,
    Sd,an,fK,gz a hne,gM a hne]
  | _=>simp [q,next,cfg,Sc,h,bB,ck.c6,
    Sd,an,fK,gz a hne,gM a hne]
 change (next (Sc M))^[e.length+1] (q f e c)=q bT [] (e.reverse++c)
 induction e generalizing c with
 | nil=>simp [q,next,cfg,Sc,h,bB,ck.c6,Sd,an]
 | cons s ss ih=>
  rw [Sl,Se,g,ih]
  simp [Ul,Sh]
end et
end
section
namespace dw
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cfg)
open b3 (next bI)
structure bC where
 gU:H
 rm:H
 deriving DecidableEq,Repr
def bz (d:bC):=d.gU+d.rm+1
def a0 (d:bC):H0:=
 af d.gU++SK d.rm (.bit false)++[.comma]
def aE (a:List bC):=a.flatMap a0
structure Cut where
 g8:Bool
 eZ:List bC
 cB:List bC
 deriving Repr
def cut:List bC->Cut
 | []=>⟨true,[],[]⟩
 |⟨v,0⟩::xs=>
  let c:=cut xs
  {c with eZ:=⟨0,v⟩::c.eZ}
 |⟨v,r+1⟩::xs=>⟨false,[],⟨v+1,r⟩::xs⟩
def cO (a:List bC):=(cut a).eZ++(cut a).cB
def aZ:List bC->H
 | []=>0
 | d::xs=>d.gU+bz d*aZ xs
def cT (a:List bC):=(a.map bz).prod
lemma vq (a:List bC):aZ a<cT a:=by
 induction a with
 | nil=>decide
 | cons d a ih=>
  change d.gU+bz d*aZ a<bz d*cT a
  have b:bz d*(aZ a+1)<=bz d*cT a:=SD _ ih
  rw [Nat.mul_succ] at b
  have:d.gU<bz d:=by unfold bz;omega
  omega
lemma np (a:List bC):(cO a).map bz=a.map bz:=by
 induction a with
 | nil=>rfl
 | cons d a ih=>
    rcases d with ⟨v,_|r⟩
    · change bz ⟨0,v⟩ :: (cO a).map bz = bz ⟨v,0⟩ :: a.map bz
      simp [bz,ih]
    · simp [cO, cut,bz,Sk,TC]
lemma wc (a:List bC):
  aZ (cO a)+(if (cut a).g8 then cT a else 0)=aZ a+1:=by
 induction a with
 | nil=>decide
 | cons d a ih=>
    rcases d with ⟨v,_|r⟩
    · change (0 + bz ⟨0,v⟩ * aZ (cO a)) +
        (if (cut a).g8 then bz ⟨v,0⟩ * cT a else 0) = v + bz ⟨v,0⟩ * aZ a + 1
      cases h : (cut a).g8 <;> simp [h,bz] at ih ⊢ <;> nlinarith
    · change (v+1+bz ⟨v+1,r⟩*aZ a)+(if false then cT _ else 0) = v+bz ⟨v,r+1⟩*aZ a+1
      simp [bz]; ring
lemma x8 (a:List bC):(cut a).g8=true↔aZ a+1=cT a:=by
 have b:=wc a
 have v:=vq a
 have h:=vq (cO a)
 have c:cT (cO a)=cT a:=congrArg List.prod (np a)
 rw [c] at h
 cases e:(cut a).g8<;>simp [e] at b ⊢<;>omega
lemma Md (a:List bC) (h:(cut a).g8=true):aZ (cO a)=0:=by
 have v:=wc a
 simp only [h,↓reduceIte,(x8 a).1 h] at v
 omega
inductive aN where
 | aF | cE | l3 | aJ (g8:Bool) | ag (g8:Bool)
 deriving DecidableEq,Fintype
variable{K L:Type}[DecidableEq K]
def ax (p:AddPorts K) (a:aN->L):aN->ay K L
 | .aF=>ck.c6 p.src (an (a (.aJ true))) fun s=>
  match s with
  | .bit true=>.push p.dst (fun _=>aL) (an (a .aF))
  | .bit false=>.push p.src (fun _=>aL) (an (a .cE))
  | .comma=>an (a .l3)
  | _=>an (a (.aJ true))
 | .cE=>.pop p.dst (fun _ s=>s.isSome) (.branch id
  (.push p.src (fun _=>aL) (an (a .cE))) (an (a (.aJ false))))
 | .l3=>.pop p.dst (fun _ s=>s.isSome) (.branch id
  (.push p.tmp (fun _=>.bit false) (an (a .l3)))
  (.push p.tmp (fun _=>.comma) (an (a .aF))))
 | .aJ b=>et.bB p.tmp p.src (a (.aJ b)) (a (.ag b))
 | .ag _=>.halt
def cI (M:L->ay K L) (p:AddPorts K) (a:aN->L):Prop:=
 ∀ s,(∀ b,s≠.ag b)->M (a s)=ax p a s
def mZ:List bC->H
 | []=>1
 |⟨v,0⟩::xs=>2*v+2+mZ xs
 |⟨v,_+1⟩::_=>2*v+2
def c5 (a:List bC):=mZ a+((aE (cut a).eZ).length+1)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
variable (M:L->ay K L) (p:AddPorts K) (ab:aN->L) (ok:cI M p ab)
 (base:qZ1 K)
private def q (l:aN) (w:H0) (n:H) (a:H0):=
 Y (cfg (ab l) (p.aq base w (af n) a))
include ok in
lemma CZ (v b:H) (a c:H0):
  (next (Sc M))^[v] (q p ab base .aF (af v++a) b c)=
   q p ab base .aF a (b+v) c:=by
 have d (s:H0) (n:H):next (Sc M) (q p ab base .aF (aL::s) n c)=
   q p ab base .aF s (n+1) c:=by
  simp [q,next,cfg,Sc,ok .aF (by simp),ax,ck.c6,Sd,an,
   af,Sg]
 induction v generalizing b with
 | zero=>simp [af]
 | succ v ih=>
  rw [show af (v+1)++a=aL::(af v++a) by simp [af,Sg],
   Se,d,ih,show b+1+v=b+(v+1) by omega]
include ok in
lemma KN (v:H) (a b:H0):
  (next (Sc M))^[v+1] (q p ab base .cE a v b)=
   q p ab base (.aJ false) (af v++a) 0 b:=by
 have c (s:H0) (n:H):next (Sc M) (q p ab base .cE s (n+1) b)=
   q p ab base .cE (aL::s) n b:=by
  simp [q,next,cfg,Sc,ok .cE (by simp),ax,Sd,an,af,Sg]
 induction v generalizing a with
 | zero=>simp [q,next,cfg,Sc,ok .cE (by simp),ax,Sd,an,af]
 | succ v ih=>
  rw [Se,c,ih]
  simp [af,SE,Sh]
include ok in
lemma NY (v:H) (a b:H0):
  (next (Sc M))^[v+1] (q p ab base .l3 a v b)=
   q p ab base .aF a 0 (.comma::(SK v (.bit false)++b)):=by
 have c (s:H0) (n:H):next (Sc M) (q p ab base .l3 a (n+1) s)=
   q p ab base .l3 a n (.bit false::s):=by
  simp [q,next,cfg,Sc,ok .l3 (by simp),ax,Sd,an,af,Sg]
 induction v generalizing b with
 | zero=>simp [q,next,cfg,Sc,ok .l3 (by simp),ax,Sd,an,af]
 | succ v ih=>
  rw [Se,c,ih]
  simp [SE,Sh]
include ok in
lemma My (b:List bC) (a:H0):
  (next (Sc M))^[mZ b] (q p ab base .aF (aE b) 0 a)=
   q p ab base (.aJ (cut b).g8) (aE (cut b).cB) 0
    ((aE (cut b).eZ).reverse++a):=by
 induction b generalizing a with
 | nil=>simp [mZ,cut,aE,q,next,cfg,Sc,ok .aF (by simp),ax,ck.c6,
   Sd,an]
  | cons d b ih =>
    rcases d with ⟨v,_|r⟩
    · let t := aE b
      have e := CZ M p ab ok base v 0 (.comma::t) a
      rw [Si] at e
      have c : (next (Sc M))^[1] (q p ab base .aF (.comma::t) v a) =
          q p ab base .l3 t v a := by
        simp [q,next,cfg,Sc,ok .aF (by simp),ax,ck.c6,Sd,an]
      have h := a4 (a4 (a4 e c) (NY M p ab ok base v t a)) (ih _)
      simpa [mZ,cut,aE,a0,t,af,Tp,Sh,Nat.two_mul,SH,
        Sk,TC] using h
    · let t := SK r (.bit false) ++ [.comma] ++ aE b
      have e := CZ M p ab ok base v 0 (.bit false::t) a
      rw [Si] at e
      have i : (next (Sc M))^[1] (q p ab base .aF (.bit false::t) v a) =
          q p ab base .cE (aL::t) v a := by
        simp [q,next,cfg,Sc,ok .aF (by simp),ax,ck.c6,Sd,an]
      have h := a4 (a4 e i) (KN M p ab ok base v (aL::t) a)
      have f : SK (r+1) (.bit false : aQ) = .bit false :: SK r (.bit false) :=
        Sg
      have g : SK (v+1) aL = SK v aL ++ [aL] := SE
      simpa [mZ,cut,aE,a0,t,af,f,g,Sh,
        Nat.two_mul,SH,Sk,TC] using h
include ok in
lemma D9 (a:List bC):
  (next (Sc M))^[c5 a] (Y (cfg (ab .aF) (p.aq base (aE a) [] [])))=
   Y (cfg (ab (.ag (cut a).g8)) (p.aq base (aE (cO a)) [] [])):=by
 let c:=cut a
 have b (s w:H0):bI (p.aq base [] [] []) p.tmp p.src s w=p.aq base w [] s:=by
  funext k
  by_cases f:k=p.tmp
  · subst k;simp [bI]
  by_cases e:k=p.src
  · subst k;simp [bI,p.ts.symm]
  simp [bI,f,e,AddPorts.aq,Sb]
 have h:=My M p ab ok base a []
 simp only [Sj] at h
 have d:=et.ks M p.ts (ab (.aJ c.g8)) (ab (.ag c.g8))
  (ok _ (by simp)) (p.aq base [] [] []) (aE c.eZ).reverse (aE c.cB)
 rw [SL,SN,b,b] at d
 have g:=a4 h d
 simpa only [q,c,c5,cO,aE,TY,af,Uu] using g
lemma Mx (a:List bC):mZ a<=2*(aE a).length+1:=by
 induction a with
 | nil=>decide
 | cons d a ih=>
  rcases d with⟨v,_|r⟩<;>simp [mZ,aE,a0,af] at ih ⊢
  omega
lemma NK (a:List bC):(aE (cut a).eZ).length<=(aE a).length:=by
 induction a with
 | nil=>rfl
 | cons d a ih=>
  rcases d with⟨v,_|r⟩<;>simp [cut,aE,a0,af] at ih ⊢
  omega
lemma h8 (a:List bC):c5 a<=3*(aE a).length+2:=by
 unfold c5
 have h:=Mx a
 have z:=NK a
 omega
end dw
end
section
namespace oK
open dw
open iN (pT K1)
open qm (yw count AO zi)
def kl{b:H}(i:Z b):bC:=⟨i.val,b - (i.val+1)⟩
@[simp] lemma M3{b:H}(i:Z b):bz (kl i)=b:=by
 simp only [bz,kl]
 omega
def w0{b:H}:(d:H)->(Z d->Z b)->List bC
 | 0,_=>[]
 | d+1,f=>w0 d (Fin.tail f)++[kl (f 0)]
@[simp] lemma Fo (xs ys:List bC):
 cT (xs++ys)=cT xs*cT ys:=by simp [cT]
@[simp] lemma QA{b:H}(d:H) (f:Z d->Z b):
  cT (w0 d f)=b^d:=by
 induction d with
 | zero=>rfl
 | succ d ih=>
  rw [w0,Fo,ih]
  simp [cT,pow_succ]
variable{α β:Type*}
lemma q3{c b:List bC}(f:c.map bz=b.map bz) (e:aZ c=aZ b):c=b:=by
 induction c generalizing b with
 | nil=>cases b<;>simp_all
 | cons x c ih=>
  cases b with
  | nil=>simp at f
  | cons y b=>
   simp only [SG,List.cons.injEq] at f
   obtain⟨hr,ht⟩:=f
   have a (d:bC) (zs:List bC):aZ (d::zs)%bz d=d.gU:=by
    rw [aZ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    unfold bz;omega
   have g:x.gU=y.gU:=by rw [<-a x c,<-a y b,e,hr]
   have h:x=y:=by cases x;cases y;simp [bz] at hr g;congr 1;omega
   subst y
   simp only [aZ,Nat.add_left_cancel_iff] at e
   exact congrArg (x::·) (ih ht (Nat.mul_left_cancel (by unfold bz;omega) e))
end oK
end
section
namespace kP
open Computability Turing
open a7 (aQ ay an aL af)
open bf (AddPorts cfg)
open b3 (next)
open dw (bC aN bz aE a0 aZ cT cO c5 cut)
def mh (a:List bC):List bC:=(a.map bz).map (fun b=>⟨0,b-1⟩)
lemma DM (a:List bC):(mh a).map bz=a.map bz:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>
  change bz ⟨0,bz x-1⟩::(mh a).map bz=bz x::a.map bz
  simp [bz,ih]
@[simp] lemma DN (xs:List bC):aZ (mh xs)=0:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>change 0+bz _*aZ (mh xs)=0;simp [ih]
lemma Eb (a:List bC):mh (cO a)=mh a:=
 congrArg (List.map (fun b=>(⟨0,b-1⟩:bC))) (dw.np a)
lemma zK (a:List bC):cT (cO a)=cT a:=
 congrArg List.prod (dw.np a)
lemma xT (a:List bC):(aE a).length=(a.map bz).sum:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [aE,a0,af,bz] at ih ⊢;omega
lemma Ea (a:List bC):(aE (cO a)).length=(aE a).length:=by
 rw [xT,xT,dw.np]
lemma B9 (a:List bC) (h:aZ a+1<cT a):
  (cut a).g8=false∧aZ (cO a)=aZ a+1:=by
 have b:(cut a).g8=false:=by
  cases e:(cut a).g8
  · rfl
  · have:=(dw.x8 a).mp e;omega
 exact⟨b,by simpa [b] using dw.wc a⟩
lemma Qt (a:List bC) (h:aZ a+1=cT a):
  (cut a).g8=true∧cO a=mh a:=by
 have b:=(dw.x8 a).mpr h
 exact⟨b,oK.q3
  ((dw.np a).trans (DM a).symm)
  ((dw.Md a b).trans (DN a).symm)⟩
variable{X K L:Type}[DecidableEq K]
def kK:H->List bC->List (List bC)
 | 0,_=>[]
 | n+1,xs=>xs::kK n (cO xs)
lemma Qi (n:H) (a:List bC) (h:aZ a+n<=cT a):
  (kK n a).map aZ=Vb (aZ a) n:=by
 induction n generalizing a with
 | zero=>rfl
 | succ n ih=>
  cases n with
  | zero=>rfl
  | succ n=>
   obtain⟨_,hv⟩:=B9 a (by omega)
   have b:aZ (cO a)+(n+1)<=cT (cO a):=by rw [zK,hv];omega
   rw [kK,SG,ih _ b,Vf,hv]
   rfl
def result (a:List bC->X->X):H->List bC->X->X
 | 0,_,x=>x
 | n+1,ds,x=>result a n (cO ds) (a ds x)
def ba (b:List bC->X->X) (a:List bC->X->H):H->List bC->X->H
 | 0,_,_=>0
 | n+1,ds,x=>(a ds x+c5 ds)+ba b a n (cO ds) (b ds x)
lemma d4 (e:List bC->X->X) (a:List bC->X->H) (T:H)
  (f:∀ d x,a d x≤T) (n:H) (d:List bC) (x:X):
  ba e a n d x<=n*(T+3*(aE d).length+2):=by
 induction n generalizing d x with
 | zero=>simp [ba]
 | succ n ih=>
  have h:=ih (cO d) (e d x)
  rw [Ea] at h
  have c:=dw.h8 d
  have b:=f d x
  rw [ba,SF]
  omega
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
section Execution
variable (M:L->ay K L) (p:AddPorts K) (ab:aN->L)
 (ok:dw.cI M p ab)
 (aa:X->qZ1 K) (bn:List bC->X->X) (steps:List bC->X->H)
def vH (a:qZ5):Prop:=∀ ds x,ds.map bz=a->(next (Sc M))^[steps ds x]
 (Y (cfg (ab (.ag false)) (p.aq (aa x) (aE ds) [] [])))=
 Y (cfg (ab .aF) (p.aq (aa (bn ds x)) (aE ds) [] []))
include ok in
lemma rL (c:qZ5) (e:vH M p ab aa bn steps c)
  (n:H) (b:List bC) (x:X) (d:b.map bz=c) (h:aZ b+(n+1)=cT b):
  (next (Sc M))^[ba bn steps (n+1) b x]
   (Y (cfg (ab (.ag false)) (p.aq (aa x) (aE b) [] [])))=
   Y (cfg (ab (.ag true)) (p.aq (aa (result bn (n+1) b x)) (aE (mh b)) [] [])):=by
 have first (zs:List bC) (a:X) (hs:zs.map bz=c):=a4 (e zs a hs)
  (dw.D9 M p ab ok (aa (bn zs a)) zs)
 induction n generalizing b x with
 | zero=>
  obtain⟨hb,hw⟩:=Qt b h
  simpa [ba,result,hb,hw] using first b x d
 | succ n ih=>
  obtain⟨hb,hv⟩:=B9 b (by omega)
  have g:aZ (cO b)+(n+1)=cT (cO b):=by rw [zK,hv];omega
  have f:=first b x d
  rw [hb] at f
  simpa only [ba,result,Eb] using (a4 f (ih _ _ ((dw.np b).trans d) g))
include ok in
lemma Iv (a:List bC) (x:X) (c:vH M p ab aa bn steps (a.map bz))
  (d:aZ a=0):
  (next (Sc M))^[ba bn steps (cT a) a x]
   (Y (cfg (ab (.ag false)) (p.aq (aa x) (aE a) [] [])))=
   Y (cfg (ab (.ag true)) (p.aq (aa (result bn (cT a) a x)) (aE a) [] [])):=by
 obtain⟨n,hn⟩:∃ n,cT a=n+1:=UM (by have:=dw.vq a;omega)
 have b:mh a=a:=oK.q3 (DM a) ((DN a).trans d.symm)
 rw [hn]
 simpa only [b] using rL M p ab ok aa bn steps _ c n a x rfl (by omega)
include ok in
def xj (T:H) (c:List bC) (x:X)
  (d:∀ b a,b.map bz=c.map bz->Sa (Sc M)
   (cfg (ab (.ag false)) (p.aq (aa a) (aE b) [] []))
   (Y (cfg (ab .aF) (p.aq (aa (bn b a)) (aE b) [] []))) T)
  (g:aZ c=0):
  Sa (Sc M)
   (cfg (ab (.ag false)) (p.aq (aa x) (aE c) [] []))
   (Y (cfg (ab (.ag true)) (p.aq (aa (result bn (cT c) c x)) (aE c) [] [])))
   (cT c*(T+3*(aE c).length+2)):=by
 let s:=fun (b:List bC) (a:X)=>if h:b.map bz=c.map bz then (d b a h).steps else 0
 have e (b a):s b a<=T:=by
  by_cases h:b.map bz=c.map bz
  · simpa [s,h] using (d b a h).steps_le_m
  · simp [s,h]
 have f:vH M p ab aa bn s (c.map bz):=by
  intro b a h
  rw [show s b a=(d b a h).steps by simp only [s,dif_pos h]]
  exact (d b a h).evals_in_steps
 exact⟨⟨_,Iv M p ab ok aa bn s c x f g⟩,
  d4 bn s T e _ c x⟩
end Execution
namespace D0
end D0
end kP
end
section
namespace fp
open dw (bC bz aZ aE cT cO)
open oK (kl M3 q3)
open kP (kK result)
open e7 (cF)
def eV{n k:H}(w:cF n k):List (bC×bC):=
 w.map (fun p=>(kl p.1,kl p.2))
def dM{n k:H}(w:cF n k):List bC:=
 (eV w).flatMap (fun p=>[p.1,p.2])
def es (n k:H):H->qZ5
 | 0=>[]
 | d+1=>n::k::es n k d
lemma Cg{n k:H}(v:Z n×Z k) (w:cF n k):
 dM (v::w)=kl v.1::kl v.2::dM w:=rfl
lemma uC{n k:H}(w:cF n k):
  (dM w).map bz=es n k w.length:=by
 induction w with
 | nil=>rfl
 | cons v w ih=>simp [Cg,ih,es]
lemma Mi{n k:H}(w:cF n k):
  cT (dM w)=(n*k)^w.length:=by
 rw [cT,uC]
 induction w with
 | nil=>rfl
 | cons v w ih=>
  simp only [Sl,es,List.prod_cons,ih,pow_succ]
  ac_rfl
lemma Ci{n k:H}(w:cF n k):
  (aE (dM w)).length=w.length*(n+k):=by
 rw [kP.xT,uC]
 induction w with
 | nil=>simp [es]
 | cons v w ih=>simp [es,ih,SF];omega
lemma AB{b:H}(x:bC) (h:bz x=b):
  ∃ a:Z b,kl a=x:=by
 rcases x with⟨u,f⟩
 change u+f+1=b at h
 refine⟨⟨u,by omega⟩,?_⟩
 simp only [kl]
 congr 1
 omega
lemma P3{n k d:H}(b:List bC)
  (h:b.map bz=es n k d):
  ∃ w:cF n k,w.length=d∧dM w=b:=by
 induction d generalizing b with
 | zero=>
  cases b<;>simp_all [es,dM,eV]
 | succ d ih=>
  cases b with
  | nil=>simp [es] at h
  | cons u b=>
   cases b with
   | nil=>simp [es] at h
   | cons a cB=>
    obtain⟨hu,ha,hr⟩:bz u=n∧bz a=k∧cB.map bz=es n k d:=by
     simpa [es] using h
    obtain⟨w,hw,rfl⟩:=ih cB hr
    obtain⟨v,rfl⟩:=AB u hu
    obtain⟨l,rfl⟩:=AB a ha
    exact⟨(v,l)::w,by simp [hw],rfl⟩
lemma ON{c:H}{a b:List bC}(h:b∈kK c a):
  b.map bz=a.map bz:=by
 induction c generalizing a with
 | zero=>simp [kK] at h
 | succ m ih=>
  rcases List.mem_cons.mp h with rfl | ht
  · rfl
  · exact (ih ht).trans (dw.np _)
lemma DE (b a:List bC) (c:aZ b=0)
  (d:a.map bz=b.map bz):a∈kK (cT b) b:=by
 have f:aZ a<cT b:=by
  rw [<-show cT a=cT b from congrArg List.prod d]
  exact dw.vq _
 have e:=kP.Qi (cT b) b (by simp [c])
 have g:aZ a∈(kK (cT b) b).map aZ:=by
  rw [e,c]
  simpa using f
 obtain⟨ds,hd,hv⟩:=List.mem_map.mp g
 exact q3 ((ON hd).trans d.symm) hv ▸ hd
lemma IP{n k d:H}(a:List bC) (c:aZ a=0)
  (e:a.map bz=es n k d) (w:cF n k) (b:w.length=d):
  dM w∈kK (cT a) a:=
 DE _ _ c (by rw [uC,b,e])
lemma MQ{X:Type}(b:List bC->X->X) (P:X->Prop)
  (e:∀ ds x,P x->P (b ds x)) (a:H) (c:List bC) (x:X)
  (d:P x):P (result b a c x):=by
 induction a generalizing x c with
 | zero=>exact d
 | succ f ih=>exact ih _ _ (e _ _ d)
lemma BG{X:Type}(b:List bC->X->X) (P:X->Prop)
  (i:∀ ds x,P x->P (b ds x)) (d:H) (e a:List bC)
  (g:∀ x,P (b a x)) (x:X) (c:a∈kK d e):
  P (result b d e x):=by
 induction d generalizing e x with
 | zero=>simp [kK] at c
 | succ f ih=>
  rcases List.mem_cons.mp c with rfl | h
  · exact MQ b P i f (cO a) (b a x) (g x)
  · exact ih _ _ h
end fp
end
section
namespace eh
open dw (bC bz cT aZ)
open fp (dM es)
open e7 (cF b2)
open oK (kl)
variable{n k:H}
def a6 [NeZero n] [NeZero k]:List bC->cF n k
 | u::a::ds=>(Fin.ofNat n u.gU,Fin.ofNat k a.gU)::a6 ds
 | _=>[]
lemma CI [NeZero n] [NeZero k] (w:cF n k):a6 (dM w)=w:=by
 induction w with
 | nil=>rfl
 | cons v w ih=>
  rw [fp.Cg,a6,ih]
  congr 1
  apply Prod.ext<;>apply Ty<;>exact Nat.mod_eq_of_lt (by first | exact v.1.isLt | exact v.2.isLt)
def jl{R:Type}(a:R->H) (c:R):Option R->Option R
 | none=>Y c
 | some b=>some (if a c<a b then c else b)
lemma NQ{R:Type}(d:R->H) (c:R) (a:Option R):
  ∃ q,jl d c a=Y q∧d q≤d c:=by
 cases a with
 | none=>exact⟨_,rfl,le_rfl⟩
 | some b=>
  by_cases h:d c<d b
  · exact⟨c,by simp [jl,h],le_rfl⟩
  · exact⟨b,by simp [jl,h],le_of_not_gt h⟩
lemma KM{R:Type}(a:R->H) (c b:R):
  ∃ q,jl a c (Y b)=Y q∧a q≤a b:=by
 by_cases h:a c<a b
 · exact⟨c,by simp [jl,h],h.le⟩
 · exact⟨b,by simp [jl,h],le_rfl⟩
variable [NeZero k] (adj:qZ2 n) (t:H) (bs:List (List (Z n)))
def gd [NeZero n] (a:List bC):=
 jl (ea.cost adj) (b2 adj t bs (a6 (n:=n) (k:=k) a))
def pq [NeZero n] (a:List bC):qZ3 n:=
 (kP.result (gd (k:=k) adj t bs) (cT a) a none).getD 1
lemma Io [NeZero n] (a:List bC) (i:aZ a=0)
  (j:a.map bz=es n k (bs.length*t^2))
  (w:cF n k) (f:w.length=bs.length*t^2):
  ea.cost adj (pq (k:=k) adj t bs a)<=
   ea.cost adj (b2 adj t bs w):=by
 let c:=ea.cost adj
 let e:=c (b2 adj t bs w)
 let P (s:Option (qZ3 n)):=∃ q,s=Y q∧c q≤e
 have g ds s (h:P s):P (gd (k:=k) adj t bs ds s):=by
  obtain⟨b,rfl,hb⟩:=h
  obtain⟨q,hq,hc⟩:=KM c (b2 adj t bs (a6 (k:=k) ds)) b
  exact⟨q,hq,hc.trans hb⟩
 have d s:P (gd (k:=k) adj t bs (dM w) s):=by
  simpa only [P,gd,CI,e] using NQ c (b2 adj t bs w) s
 obtain⟨q,hq,hc⟩:=fp.BG _ P g (cT a)
  a (dM w) d none (fp.IP a i j w f)
 simpa only [pq,hq,Tx] using hc
def mg [NeZero n] (d:H):List bC:=
 dM (SK d ((0:Z n),(0:Z k)))
lemma vC [NeZero n] (d:H):
 (mg (n:=n) (k:=k) d).map bz=es n k d:=by simp [mg,fp.uC]
lemma vD [NeZero n] (d:H):aZ (mg (n:=n) (k:=k) d)=0:=by
 induction d with
 | zero=>rfl
 | succ d ih=>
  change 0+bz _*(0+bz _*aZ (mg (n:=n) (k:=k) d))=0
  simp [ih]
def aO:qZ3 n:=
 if hn:n=0 then 1 else
  let _:NeZero n:=⟨hn⟩
  pq (k:=k) adj t bs (mg (n:=n) (k:=k) (bs.length*t^2))
lemma Ma (w:cF n k) (b:w.length=bs.length*t^2):
  ea.cost adj (aO (k:=k) adj t bs)<=ea.cost adj (b2 adj t bs w):=by
  by_cases a : n = 0
  · subst n
    simp [ea.cost]
  · let _ : NeZero n := ⟨a⟩
    simp only [aO, dif_neg a]
    exact Io _ _ _ _ (vD _) (vC _) _ b
open f7 oF
def gq (a:ℚ){n:H}(b:qZ2 n):qZ3 n:=
 let _:NeZero (bZ a):=⟨(oU a).ne'⟩
 aO (k:=bZ a) b (b8 a) (bL n (oU a))
lemma D6 (a:ℚ) (c:0<a){n:H}(b:qZ2 n)
  (d:qZ3 n):
  (ea.cost b (gq a b):ℚ)<=
   (ea.cost b d:ℚ)+a*(n:ℚ)^2:=by
 let _:NeZero (bZ a):=⟨(oU a).ne'⟩
 have e:=e7.Hn b (b8 a) (CX a)
  (bL n (oU a)) (A2 n _) (mem_flatten _) _ d
  (Ma (k:=bZ a) b _ _)
 have g:=PS a c n
 have f:=lG n (bZ a) (b8 a) (oU a)
 unfold gq
 linarith
end eh
end
section
namespace oN
open cS
open sW (n8 Cu)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.oz
def b1{n:H}(b:Tolerance) (A:bx n) (a m:H) (h:a+m<=n):a3 m:=
 eh.gq (n8 b) (dN A a m h)
def pC{n:H}(a:Tolerance) (A:bx n):a3 n:=
 bP.j1 A (b1 a A)
lemma Kx {n:H} (A:bx n) (e:IsTournament ⟨n,A⟩)
  (d:∀ (u:Z n) (τ:a3 n),
   (∀ x y,x≠u->y≠u->(τ x<τ y↔x<y))->cost A 1≤cost A τ)
  (b:Tolerance) (p:a3 n):
  (cost A (pC b A):ℝ)<=
   (cost A p:ℝ)+((b.val/5:ℚ):ℝ)*(cost A 1:ℝ):=by
  rw [pC, bP.CN]
  apply Kw e d b (eX A (b1 b A))
  · intro a m ha
    dsimp only
    intro _ opt
    apply le_trans (Nat.cast_le.mpr (O0 A (b1 b A) a m ha))
    exact eh.D6 (n8 b) (Cu b) _ opt
  · intro a m ha
    dsimp only
    intro f _ k hk1 hk2 c hl hr
    exact O1 A (b1 b A) a m ha f k hk1 hk2 c hl hr
def gq (b:Tolerance) (aY:Input):a3 aY.1:=
 let a:=bV.jS aY
 let A:=fun i j=>aY.2 (a.symm i) (a.symm j)
 a.trans (pC b A)
lemma LH (c:Tolerance) (aY:Input) (m:IsTournament aY)
  (b:a3 aY.1):
  (cost aY.2 (gq c aY):ℚ)<=(1+c.val)*(cost aY.2 b:ℚ):=by
 let a:=bV.jS aY
 let A:=fun i j=>aY.2 (a.symm i) (a.symm j)
 let d:=a.symm.trans b
 obtain⟨reported,degreeOrder,henc,hdegree,hsorted,hlocal⟩:=
  bV.MP aY
 have r:a=reported:=by
  ext i
  exact congrFun (List.ofFn_injective henc) i
 subst reported
 have f:IsTournament ⟨aY.1,A⟩:=
  BJ m ⟨a.symm,a.symm.injective⟩
 have k:cost A 1=cost aY.2 a:=by
  have g:a.trans (1:a3 aY.1)=a:=by ext;rfl
  simpa only [g] using (tN aY.2 a 1).symm
 have s (u:Z aY.1) (τ:a3 aY.1)
   (hτ:∀ x y,x≠u->y≠u->(τ x<τ y↔x<y)):cost A 1≤cost A τ:=by
  rw [k,<-tN aY.2 a τ]
  apply hlocal (a.symm u)
  intro x y hx hy
  apply hτ
  · exact fun h=>hx (a.injective (h.trans (a.apply_symm_apply u).symm))
  · exact fun h=>hy (a.injective (h.trans (a.apply_symm_apply u).symm))
 have t:=GJ m degreeOrder b hsorted
 have q:(cost A 1:ℝ)<=5*(cost aY.2 b:ℝ):=by
  rw [k]
  exact_mod_cast hdegree.trans t
 have l:=Kx A f s c d
 have n:cost aY.2 (gq c aY)=cost A (pC c A):=
  tN aY.2 a _
 have o:cost A d=cost aY.2 b:=by
  have e:a.trans d=b:=by ext v;simp [d]
  simpa only [e] using (tN aY.2 a d).symm
 rw [o] at l
 rw [n]
 have w:(0:ℝ)<(c.val:ℝ):=by exact_mod_cast c.property
 have z:=mul_le_mul_of_nonneg_left q (show 0<=(c.val:ℝ)/5 by positivity)
 have p:(cost A (pC c A):ℝ)<=
   (1+(c.val:ℝ))*(cost aY.2 b:ℝ):=by
  push_cast at l
  linarith
 exact_mod_cast p
end oN
end
section
namespace jv
open oF
def ny (x a:H):H:=(x+a-1)/a
def dJ (a b:H):H:=ny (2*b) a+1
def eH (a b:H):H:=ny (2*dJ a b*b) a+1
lemma z4 (x a:H):ny x a=⌈(x:ℚ)/a⌉₊:=by
 by_cases c:a=0
 · simp [c,ny]
 have b:0<a:=Sm c
 have ha':0<(a:ℚ):=by exact_mod_cast b
 change x ⌈/⌉ a=_
 apply eq_of_forall_ge_iff
 intro k
 rw [ceilDiv_le_iff_le_mul b,Nat.ceil_le,div_le_iff₀ ha',mul_comm (k:ℚ)]
 norm_cast
lemma Mq (a b:H):
  dJ a b=bZ ((a:ℚ)/b)∧eH a b=b8 ((a:ℚ)/b):=by
 have c:dJ a b=bZ ((a:ℚ)/b):=by
  unfold dJ bZ
  rw [z4]
  push_cast
  rw [div_div_eq_mul_div]
 refine⟨c,?_⟩
 unfold eH b8
 rw [z4,c]
 push_cast
 rw [div_div_eq_mul_div]
open Turing
end jv
end
section
namespace hF
open jv oF f7
open jw ni dQ
open cS
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Input Tolerance IsTournament)
def dz (a:H):=a^3
def dy (b:H):=(5^3*4*350*400^2)*b^3
lemma Ct (c:Tolerance) (a b:H) (h:(a:ℚ)/b=c.val):
  (dz a:ℚ)/(dy b:ℚ)=sW.n8 c:=by
 have d:b≠0:=by
  intro e
  have hz':c.val=0:=by simpa [e] using h.symm
  exact c.property.ne' hz'
 have hb':(b:ℚ)≠0:=by exact_mod_cast d
 unfold dz dy sW.n8
 rw [<-h]
 push_cast
 field_simp [hb']
 ring
lemma Bn (a:Tolerance):
  (a.val.num.natAbs:ℚ)/a.val.den=a.val:=by
 have b:(a.val.num.natAbs:ℚ)=(a.val.num:ℚ):=by
  rw [<-Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a.property.le)]
 simpa only [b] using Rat.num_div_den a.val
end hF
end
section
namespace lD
open cS f7 jv oF
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Tolerance Input IsTournament cost)
open hF (Bn Ct dz dy)
def md{n:H}(a:bx n) (k t:H) (b:0<k):a3 n:=
 let _:NeZero k:=⟨b.ne'⟩
 eh.aO (k:=k) a t (bL n b)
def gq{n:H}(a b:H) (c:bx n):a3 n:=
 md c (dJ a b) (eH a b) (by simp [dJ])
lemma HR{n:H}(a b:H) (c:bx n):
  gq a b c=eh.gq ((a:ℚ)/b) c:=by
 obtain⟨hk,ht⟩:=Mq a b
 have d (k k' t t':H) (h:0<k) (h':0<k') (h₁:k=k') (h₂:t=t'):
   md c k t h=md c k' t' h':=by subst k';subst t';rfl
 exact d _ _ _ _ _ _ hk ht
def ux (a b:H) (g:Input):a3 g.1:=
 let c:=bV.jS g
 let A:=fun i j=>g.2 (c.symm i) (c.symm j)
 c.trans (bP.j1 A (fun x m h=>
  gq (dz a) (dy b) (dN A x m h)))
lemma Lz (a:Tolerance) (g:Input):
  ux a.val.num.natAbs a.val.den g=oN.gq a g:=by
 unfold ux oN.gq oN.pC oN.b1
 simp only [HR,Ct a _ _ (Bn a)]
lemma M0 (a:Tolerance) (g:Input) (c:IsTournament g) (b:a3 g.1):
  (cost g.2 (ux a.val.num.natAbs a.val.den g):ℚ)<=(1+a.val)*cost g.2 b:=by
 rw [Lz]
 exact oN.LH a g c b
end lD
end
section
namespace eL
open Computability
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open cS bP ch
open hF (dz dy)
open jv (dJ eH)
def b1{n:H}(A:bx n) (k t:H) (b:0<k):e3 n:=
 fun a m h=>lD.md (dN A a m h) k t b
def aw{n:H}(A:bx n) (k t:H) (a:0<k):c2:=
 dk A (b1 A k t a) (n+1) le_rfl
def gT (g:Input):bx g.1:=
 let a:=bV.jS g
 fun i j=>g.2 (a.symm i) (a.symm j)
def Bl (a b:H) (g:Input):e3 g.1:=
 b1 (gT g) (dJ (dz a) (dy b))
  (eH (dz a) (dy b)) (by simp [dJ])
def qT (a b:H) (g:Input):c2:=
 dk (gT g) (Bl a b g) (g.1+1) le_rfl
def mX (a:Tolerance) (g:Input):qZ5:=
 aB (lD.ux a.val.num.natAbs a.val.den g)
lemma L2 (a:Tolerance) (g:Input) (b:IsTournament g):
  ∃ π:qZ3 g.1,mX a g=St (fun v:Z g.1=>(π v).val)∧
   ∀ p:qZ3 g.1,(cost g.2 π:ℚ)≤(1+a.val)*cost g.2 p:=
 ⟨_,rfl,lD.M0 a g b⟩
end eL
end
section
namespace a9
open Turing Computability
open a7 (ay aQ an)
open b3 (next)
variable{K L:Type}[DecidableEq K]
def aG (a:L) (b:qZ1 K):Uf (fun _:K=>aQ) L Bool:=
 ⟨Y a,false,b⟩
def bR (k:K) (a cq:L):ay K L:=
 .pop k (fun _ s=>s.isSome) (.branch id (an a) (an cq))
lemma wK (M:L->ay K L) (k:K) (c cq:L)
  (d:M c=bR k c cq) (a:qZ1 K) (b:H0):
  (next (Sc M))^[b.length+1] (Y (aG c (Sb a k b)))=
   Y (aG cq (Sb a k [])):=by
 induction b with
 | nil=>simp [next,aG,Sc,d,bR,Sd,an]
 | cons x b ih=>
  rw [Sl,Se]
  simpa [next,aG,Sc,d,bR,Sd,an] using ih
lemma da (M:L->ay K L) (k:K) (b cq:L)
  (c:M b=bR k b cq) (a:qZ1 K):
  (next (Sc M))^[(a k).length+1] (Y (aG b a))=
   Y (aG cq (Sb a k [])):=by
 simpa using wK M k b cq c a (a k)
def aH (bT:L):List (K×L)->L
 | []=>bT
 | (_,l)::_=>l
def kL (M:L->ay K L) (bT:L):List (K×L)->Prop
 | []=>True
 | (k,l)::cB=>M l=bR k l (aH bT cB)∧kL M bT cB
def g0:List (K×L)->(qZ1 K)->qZ1 K
 | [],base=>base
 | (k,_)::cB,base=>g0 cB (Sb base k [])
def ba:List (K×L)->(qZ1 K)->H
 | [],_=>0
 | (k,_)::cB,base=>(base k).length+1+ba cB (Sb base k [])
lemma oW (b:List (K×L)) (a:qZ1 K) (k:K):
  g0 b a k=if k∈b.map Tf then [] else a k:=by
 induction b generalizing a with
 | nil=>simp [g0]
 | cons p cB ih=>
    rcases p with ⟨i,l⟩
    rw [g0, ih]
    by_cases h : k = i
    · subst k; simp
    · simp only [SG, List.mem_cons, h, false_or]
      simp [Sb, h]
lemma n6 (M:L->ay K L) (bT:L) (b:List (K×L))
  (c:kL M bT b) (a:qZ1 K):
  (next (Sc M))^[ba b a] (Y (aG (aH bT b) a))=
   Y (aG bT (g0 b a)):=by
 induction b generalizing a with
 | nil=>rfl
 | cons p cB ih=>
  rcases p with⟨k,l⟩
  change _∧_ at c
  rw [ba,Sk,Sf]
  change (next (Sc M))^[ba cB (Sb a k [])]
   ((next (Sc M))^[(a k).length+1] (Y (aG l a)))=_
  rw [da M k l (aH bT cB) c.1,ih c.2]
  rfl
def bH (b:List (K×L)) (a:qZ1 K):H:=
 (b.map (fun p=>(a p.1).length+1)).sum
lemma nH (b:List (K×L)) (a:qZ1 K):
  ba b a<=bH b a:=by
 induction b generalizing a with
 | nil=>rfl
 | cons p cB ih=>
  rcases p with⟨k,l⟩
  have c:bH cB (Sb a k [])<=bH cB a:=by
   unfold bH
   clear ih
   induction cB with
   | nil=>rfl
   | cons p cB ih=>
    simp only [SG,Tr]
    apply SJ _ ih
    by_cases h:p.1=k<;>simp [Sb,h]
  simpa [ba,bH] using SU ((ih _).trans c) ((a k).length+1)
def Cp (M:L->ay K L) (bT:L) (b:List (K×L))
  (d:kL M bT b) (c:M bT=.halt) (a:qZ1 K):
  Sa (Sc M) (aG (aH bT b) a)
   (Y ⟨none,false,g0 b a⟩) (bH b a+1) where
 steps:=ba b a+1
 evals_in_steps:=by
  change (next (Sc M))^[ba b a+1]
   (Y (aG (aH bT b) a))=_
  rw [SB,n6 M bT b d]
  simp [next,aG,Sc,c,Sd]
 steps_le_m:=TN (nH b a) 1
end a9
end
section
namespace zr
open Turing
open a7 (ay aQ af)
open bf (cfg)
open b3 (next bI)
variable{K L:Type}
variable [DecidableEq K]
abbrev DR (M:L->ay K L) (t:H) (p:L) (x:qZ1 K) (q:L) (y:qZ1 K):=
 (next (Sc M))^[t] (Y (cfg p x))=Y (cfg q y)
end zr
end
section
namespace dV
open Turing
variable{K E L L' S G:Type}[DecidableEq K] [DecidableEq E]
def dd (a:L->L'):SX (fun _:K=>G) L S->
  SX (fun _:K⊕E=>G) L' S
 | .push k f q=>.push (.inl k) f (dd a q)
 | .peek k f q=>.peek (.inl k) f (dd a q)
 | .pop k f q=>.pop (.inl k) f (dd a q)
 | .load f q=>.load f (dd a q)
 | .branch f p q=>.branch f (dd a p) (dd a q)
 | .goto f=>.goto (a∘f)
 | .halt=>.halt
def aq (b:K->List G) (a:E->List G):K⊕E->List G:=
 Sum.elim b a
def fB (b:L->L') (a:E->List G)
  (c:Uf (fun _:K=>G) L S):Uf (fun _:K⊕E=>G) L' S:=
 ⟨c.l.map b,c.var,aq c.stk a⟩
lemma lO (c:K->List G) (a:E->List G) (k:K) (b:List G):
  Sb (aq c a) (.inl k) b=
   aq (Sb c k b) a:=by
 funext i
 cases i with
 | inl j=>simp [aq,Sb]
 | inr j=>simp [aq,Sb]
lemma Pb (c:L->L') (b:E->List G)
  (q:SX (fun _:K=>G) L S) (v:S) (a:K->List G):
  Sd (dd c q) v (aq a b)=
   fB c b (Sd q v a):=by
 induction q generalizing v a with
 | push k f q ih=>simp only [dd,Sd,lO];exact ih _ _
 | peek k f q ih=>simp only [dd,Sd];exact ih _ _
 | pop k f q ih=>simp only [dd,Sd,lO];exact ih _ _
 | load f q ih=>simp only [dd,Sd];exact ih _ _
 | branch f p q ihp ihq=>cases h:f v<;>simp [dd,Sd,h,ihp,ihq]
 | goto f=>rfl
 | halt=>rfl
lemma Pg (b:L->L') (d:E->List G)
  (source:L->SX (fun _:K=>G) L S)
  (a:L'->SX (fun _:K⊕E=>G) L' S)
  (c:Uf (fun _:K=>G) L S)
  (e:∀ l,c.l=Y l->a (b l)=dd b (source l)):
  Sc a (fB b d c)=(Sc source c).map (fB b d):=by
 rcases c with⟨l,v,aa⟩
 cases l with
 | none=>rfl
 | some l=>
  simp only [fB,Ti,Sc]
  rw [e l rfl,Pb]
  rfl
lemma yU
  (source:L->SX (fun _:K=>G) L S) (e:L)
  (b:source e=.halt)
  (h d:Uf (fun _:K=>G) L S) (n:H)
  (p:d.l=Y e)
  (f:(b3.next (Sc source))^[n] (Y h)=Y d)
  (i:H) (q:i<n) (c:Uf (fun _:K=>G) L S)
  (o:(b3.next (Sc source))^[i] (Y h)=Y c):
  c.l≠Y e:=by
 intro g
 have first:Sc source c=Y ⟨none,c.var,c.stk⟩:=by
  rcases c with ⟨l,v,aa⟩
  simp only at g
  simp [Sc,g,b,Sd]
 have a:(b3.next (Sc source))^[n-i] (Y c)=Y d:=by
  rw [<-o,<-Sf]
  simpa [UC q.le] using f
 obtain⟨j,hj⟩:=UM (show n-i≠0 by omega)
 rw [hj,Se] at a
 change (b3.next (Sc source))^[j] (Sc source c)=_ at a
 rw [first] at a
 cases j with
 | zero=>
  simp only [Function.iterate_zero_apply,Option.some.injEq] at a
  have:=congrArg TM2.Cfg.l a
  simp [p] at this
 | succ j=>
  rw [Se] at a
  have m:∀ k,(b3.next (Sc source))^[k] none=none:=by
   intro k
   induction k with
   | zero=>rfl
   | succ k ih=>simpa [Se] using ih
  change (b3.next (Sc source))^[j] none=Y d at a
  rw [m] at a
  contradiction
def j5 (e:L->L') (h:E->List G)
  (source:L->SX (fun _:K=>G) L S)
  (a:L'->SX (fun _:K⊕E=>G) L' S)
  (g:L) (d:source g=.halt)
  (k:∀ l,l≠g->a (e l)=dd e (source l))
  (j f:Uf (fun _:K=>G) L S)
  (n:f.l=Y g){m:H}
  (b:Sa (Sc source) j (Y f) m):
  Sa (Sc a)
   (fB e h j) (Y (fB e h f)) m:=by
 apply b3.yV (Sc source) (Sc a)
  (fB e h) b
 intro i hi c hc
 apply Pg
 intro l hl
 apply k l
 intro o
 subst l
 exact yU source g d j f b.steps n
  b.evals_in_steps i hi c hc hl
end dV
end
section
namespace bW
open Turing
variable{K J L L' S G:Type}[DecidableEq K] [DecidableEq J]
def bd (a:K ≃ J) (b:L->L'):SX (fun _:K=>G) L S->
  SX (fun _:J=>G) L' S
 | .push k f q=>.push (a k) f (bd a b q)
 | .peek k f q=>.peek (a k) f (bd a b q)
 | .pop k f q=>.pop (a k) f (bd a b q)
 | .load f q=>.load f (bd a b q)
 | .branch f p q=>.branch f (bd a b p) (bd a b q)
 | .goto f=>.goto (b∘f)
 | .halt=>.halt
def aG (b:K ≃ J) (a:L->L')
  (c:Uf (fun _:K=>G) L S):Uf (fun _:J=>G) L' S:=
 ⟨c.l.map a,c.var,c.stk∘b.symm⟩
lemma DC (a:K ≃ J) (c:K->List G) (k:K) (b:List G):
  Sb (c∘a.symm) (a k) b=
   (Sb c k b)∘a.symm:=by
  funext j
  by_cases h : j = a k
  · subst j; simp
  · have e : a.symm j ≠ k := by intro d; exact h (by simpa using congrArg a d)
    simp [Sb, h, e]
lemma Pc (b:K ≃ J) (c:L->L')
  (q:SX (fun _:K=>G) L S) (v:S) (a:K->List G):
  Sd (bd b c q) v (a∘b.symm)=
   aG b c (Sd q v a):=by
 induction q generalizing v a with
 | push k f q ih=>simpa only [bd,Sd,Ut,
   TG,DC] using ih v (Sb a k (f v::a k))
 | peek k f q ih=>simpa only [bd,Sd,Ut,
   TG]                     using ih (f v (a   k).head?) a
 | pop k f q ih => simpa only [bd,        Sd,          Ut,
   TG,DC] using (ih (f v (a k).head?)
   (Sb a k (a k).tail))
 | load f q ih=>simp only [bd,Sd];exact ih _ _
 | branch f p q ihp ihq=>cases h:f v<;>simp [bd,Sd,h,ihp,ihq]
 | goto f=>rfl
 | halt=>rfl
lemma Ph (d:K ≃ J) (b:L->L')
  (source:L->SX (fun _:K=>G) L S)
  (a:L'->SX (fun _:J=>G) L' S)
  (c:Uf (fun _:K=>G) L S)
  (e:∀ l,c.l=Y l->a (b l)=bd d b (source l)):
  Sc a (aG d b c)=(Sc source c).map (aG d b):=by
 rcases c with⟨l,v,aa⟩
 cases l with
 | none=>rfl
 | some l=>
  simp only [aG,Ti,Sc]
  rw [e l rfl,Pc]
  rfl
def eY (h:K ≃ J) (e:L->L')
  (source:L->SX (fun _:K=>G) L S)
  (a:L'->SX (fun _:J=>G) L' S)
  (g:L) (d:source g=.halt)
  (k:∀ l,l≠g->a (e l)=bd h e (source l))
  (j f:Uf (fun _:K=>G) L S)
  (n:f.l=Y g){m:H}
  (b:Sa (Sc source) j (Y f) m):
  Sa (Sc a) (aG h e j)
   (Y (aG h e f)) m:=by
 apply b3.yV (Sc source) (Sc a)
  (aG h e) b
 intro i hi c hc
 apply Ph
 intro l hl
 apply k l
 intro o
 subst l
 exact dV.yU source g d j f
  b.steps n b.evals_in_steps i hi c hc hl
end bW
end
section
namespace cm
open Turing
variable{I K L Q S G:Type}[DecidableEq I] [DecidableEq K]
def bd (a:I ↪ K) (b:L->Q):SX (fun _:I=>G) L S->
  SX (fun _:K=>G) Q S
 | .push i f q=>.push (a i) f (bd a b q)
 | .peek i f q=>.peek (a i) f (bd a b q)
 | .pop i f q=>.pop (a i) f (bd a b q)
 | .load f q=>.load f (bd a b q)
 | .branch f l r=>.branch f (bd a b l) (bd a b r)
 | .goto f=>.goto (b∘f)
 | .halt=>.halt
private noncomputable def ku (p:I ↪ K) (a:K->List G) (b:I->List G)
  (j:K):List G:=by
 classical
 exact if h:∃ i,p i=j then b h.choose else a j
omit [DecidableEq K] [DecidableEq I] in
lemma oT (p:I ↪ K) (b:K->List G) (l:I->List G) (i:I):
  ku p b l (p i)=l i:=by
 classical
 unfold ku
 split
 next h=>exact congrArg l (p.injective h.choose_spec)
 next h=>exact Ui (h ⟨i,rfl⟩)
omit [DecidableEq K] [DecidableEq I] in
lemma uB (p:I ↪ K) (b:K->List G) (l:I->List G) (j:K) (h:∀ i,p i≠j):
 ku p b l j=b j:=by classical exact dif_neg (by simpa using h)
lemma DD (p:I ↪ K) (b:K->List G) (l:I->List G) (i:I) (xs):
  Sb (ku p b l) (p i) xs=ku p b (Sb l i xs):=by
  funext j
  by_cases h : ∃ a, p a=j
  · obtain ⟨a,rfl⟩ := h
    by_cases e : a=i
    · subst a; simp [oT]
    · simp [Ss e,Ss (p.injective.ne e),oT]
  · have c : p i ≠ j := fun e => h ⟨i,e⟩
    simp [Ss c.symm, uB p b _ j (fun a e => h ⟨a,e⟩)]
private noncomputable def aG (p:I ↪ K) (b:L->Q) (a:K->List G)
  (c:Uf (fun _:I=>G) L S):Uf (fun _:K=>G) Q S:=
 ⟨c.l.map b,c.var,ku p a c.stk⟩
lemma Es (p:I ↪ K) (c:L->Q) (a:K->List G)
  (q:SX (fun _:I=>G) L S) (r:S) (b:I->List G):
  Sd (bd p c q) r (ku p a b)=aG p c a (Sd q r b):=by
 induction q generalizing r b with
 | push i f q ih=>simpa only [bd,Sd,oT,DD] using ih r (Sb b i (f r::b i))
 | peek i f q ih=>simpa only [bd,Sd,oT] using ih (f r (b i).head?) b
 | pop i f q ih=>simpa only [bd,Sd,oT,DD] using ih (f r (b i).head?) (Sb b i (b i).tail)
 | load f q ih=>exact ih _ _
 | branch f l q hl hr=>cases h:f r<;>simp [bd,Sd,h,hl,hr]
 | goto f=>rfl
 | halt=>rfl
def run (p:I ↪ K) (a:L->Q) (P:L->SX (fun _:I=>G) L S)
  (M:Q->SX (fun _:K=>G) Q S) (k bT:L)
  (f:P bT=.halt) (n:∀ l,l≠bT->M (a l)=bd p a (P l))
  (v w:S) (x y:I->List G) (b c:K->List G) (h₁:∀ i,b (p i)=x i)
  (h₂:∀ i,c (p i)=y i) (h₃:∀ j,(∀ i,p i≠j)->c j=b j) {T:H}
  (d:Sa (Sc P) ⟨Y k,v,x⟩ (Y ⟨Y bT,w,y⟩) T):
  Sa (Sc M) ⟨Y (a k),v,b⟩ (Y ⟨Y (a bT),w,c⟩) T:=by
 classical
  have m (nX : I -> List G) (xp : K -> List G)
      (hon : ∀ i,xp (p i)=nX i) (JP : ∀ j,(∀ i,p i ≠ j) -> xp j=b j) :
      ku p b nX = xp := by
    funext j
    by_cases h : ∃ i,p i=j
    · obtain ⟨i,rfl⟩ := h; exact (oT ..).trans (hon i).symm
    · have g : ∀ i,p i ≠ j := fun i e => h ⟨i,e⟩
      exact (uB _ _ _ _ g).trans (JP j g).symm
  have t : aG p a b ⟨Y k,v,x⟩ = ⟨Y (a k),v,b⟩ := by
    simp only [aG,Ti,m x b h₁ (fun _ _ => rfl)]
  have s : aG p a b ⟨Y bT,w,y⟩ = ⟨Y (a bT),w,c⟩ := by
    simp only [aG,Ti,m y c h₂ h₃]
  refine ⟨⟨d.steps,?_⟩,d.steps_le_m⟩
  rw [<-t,<-s]
  apply (b3.yV (Sc P) (Sc M) (aG p a b) d ?_).evals_in_steps
  intro i hi aW wk
  have o := dV.yU P bT f _ _ d.steps rfl d.evals_in_steps i hi aW wk
  rcases aW with ⟨l,r,aa⟩
  cases l with
  | none => rfl
  | some l =>
    have q : l≠bT := fun e => o (by simp [e])
    simp only [aG,Ti,Sc,n l q]
    exact congrArg Y (Es p a b (P l) r aa)
end cm
end
section
namespace zu
open Turing
open a7 (ay aQ)
open bf (cfg)
open cm (bd)
open zr (DR)
variable{I K L Q:Type}
lemma GX{e:I ↪ K}{k:K}(a:∀ j,e j≠k)
 (b:¬ (∀j,e j≠k):=by decide):False:=b a
variable [DecidableEq I] [DecidableEq K]
def w5 (e:I ↪ K) (b:L->Q){P:L->ay I L}{M:Q->ay K Q}
  {p q:L}{x y:qZ1 I}{u v:qZ1 K}{t}
  (h:Sa (Sc P) (cfg p x) (Y (cfg q y)) t)
  (a:P q=.halt:=by rfl)
  (c:∀ l,l≠q->M (b l)=bd e b (P l):=by intro l h;cases l<;>first | rfl | contradiction)
  (f:∀ j,u (e j)=x j:=by intro j;fin_cases j<;>rfl)
  (d:∀ j,v (e j)=y j:=by intro j;fin_cases j<;>rfl)
  (g:∀ k,(∀ j,e j≠k)->v k=u k:=by intro k off;fin_cases k<;>first | rfl | exact (GX off).elim):
  Sa (Sc M) (cfg (b p) u) (Y (cfg (b q) v)) t:=
 cm.run e b P M p q a c false false x y u v f d g h
end zu
end
section
namespace f9
open Computability Turing
open a7 (aQ af ay an)
open bf (AddPorts cfg)
open b3 (next bI)
open bJ (a0 al)
open ch (aB)
open cS (a3)
open b0 (fa)
inductive bb where
 | aw | aF | aO | m5 | kx | aD | ao | tmp | iS
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aw,.aF,.aO,.m5,.kx,.aD,.ao,.tmp,.iS}
 complete s:=by cases s<;>decide
abbrev ah (m:H):=bb⊕Z m
abbrev bO{m:H}(s:bb):ah m:=.inl s
inductive ak where
 | aA | c4 | dC | p0 | oq
 | nB | tn (o:Ordering) | qO | kR (o:Ordering)
 | mz (aV:Bool) | nK (aV:Bool) | uN (aV:Bool)
 | rl | f0 | hit | x4
 deriving DecidableEq,Fintype
def qz:Ordering->ak
 | .eq=>.qO
 | _=>.mz false
def wj (o:Ordering):ak:=.mz (decide (o=.eq))
def oQ (a:Bool):ak:=if a then .rl else .dC
def bY (m:H):AddPorts (ah m):=⟨bO .aw,bO .aF,bO .tmp,by simp,by simp,by simp⟩
def ng (m:H):AddPorts (ah m):=
 ⟨bO .aD,bO .m5,bO .tmp,by simp,by simp,by simp⟩
def yM (m:H):AddPorts (ah m):=
 ⟨bO .ao,bO .kx,bO .tmp,by simp,by simp,by simp⟩
def wX (m:H):AddPorts (ah m):=
 ⟨bO .aD,bO .aF,bO .iS,by simp,by simp,by simp⟩
def aj (m:H):ak->ay (ah m) ak
 | .aA=>ck.dB (bY m) .aA .c4
 | .c4=>ck.dW (bY m) .c4 .dC
 | .dC=>.peek (bO .aF) (fun _ s=>s.isSome) (.branch id (an .p0) (an .x4))
 | .p0=>et.pZ (bO .aF) (bO .aD) .p0 .oq
 | .oq=>et.pZ (bO .aF) (bO .ao) .oq .nB
 | .nB=>d3.eT (ng m) .nB .tn
 | .tn o=>d3.eW (ng m) (.tn o) (qz o)
 | .qO=>d3.eT (yM m) .qO .kR
 | .kR o=>d3.eW (yM m) (.kR o) (wj o)
 | .mz cE=>a9.bR (bO .ao) (.mz cE) (.nK cE)
 | .nK cE=>et.t5 (wX m) (.uN cE) (oQ cE)
 | .uN cE=>et.uP cE (wX m) (.uN cE) (.nK cE)
 | .rl=>et.bB (bO .iS) (bO .aO) .rl .f0
 | .f0=>a9.bR (bO .aF) .f0 .hit
 | .hit | .x4=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=bO .aw
 k₁:=bO .aO
 Γ _:=aQ
 Λ:=ak
 main:=.aA
 σ:=Bool
 initialState:=false
 m:=aj m
structure Input (m:H) where
 aw:H0
 aD:H
 ao:H
 ai:qZ1 (Z m)
structure cn where
 aF:H0:=[]
 aO:H0:=[]
 aD:H:=0
 ao:H:=0
 buf:H0:=[]
def aa{m:H}(i:Input m) (s:cn):qZ1 (ah m)
 | .inl .aw=>i.aw
 | .inl .aF=>s.aF
 | .inl .aO=>s.aO
 | .inl .m5=>af i.aD
 | .inl .kx=>af i.ao
 | .inl .aD=>af s.aD
 | .inl .ao=>af s.ao
 | .inl .tmp=>[]
 | .inl .iS=>s.buf
 | .inr k=>i.ai k
def aG{m:H}(l:ak) (i:Input m) (s:cn):=cfg l (aa i s)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
private abbrev Run{m}(t:H) (p:ak) (x:qZ1 (ah m))
  (q:ak) (y:qZ1 (ah m)):=
 (next (Sc (aj m)))^[t] (Y (cfg p x))=Y (cfg q y)
lemma via{m t p q}{x y u v:qZ1 (ah m)}(h:Run t p x q y)
  (c:∀ s:bb,x (.inl s)=u (.inl s)∧y (.inl s)=v (.inl s):=by
   intro s;cases s<;>constructor<;>rfl)
  (d:∀ j,x (.inr j)=u (.inr j)∧y (.inr j)=v (.inr j):=by intro j;exact⟨rfl,rfl⟩):
  Run t p u q v:=by
 have a:x=u:=funext fun | .inl s=>(c s).1 | .inr j=>(d j).1
 have b:y=v:=funext fun | .inl s=>(c s).2 | .inr j=>(d j).2
 rwa [<-a,<-b]
variable{m:H}(i:Input m)
lemma hY (a:H0):
  (next (Sc (aj m)))^[2*i.aw.length+2] (Y (aG .aA i {aO:=a}))=
   Y (aG .dC i {aF:=i.aw,aO:=a}):=by
 have h:=ck.eI (aj m) (bY m) .aA .c4 .dC rfl rfl
  (aa i {aO:=a}) i.aw []
 rw [Sj] at h
 exact via h
lemma Ns (w:H) (a b:H0):
  (next (Sc (aj m)))^[w+1] (Y (aG .p0 i {aF:=a0 w++a,aO:=b}))=
   Y (aG .oq i {aF:=a,aO:=b,aD:=w}):=by
 have h:=et.yS (aj m) (src:=bO .aF) (dst:=bO .aD)
  (by simp) .p0 .oq rfl (aa i {aO:=b}) w 0 a
 rw [Si] at h
 exact via h
lemma Nr (w a:H) (b c:H0):
  (next (Sc (aj m)))^[a+1] (Y (aG .oq i {aF:=a0 a++b,aO:=c,aD:=w}))=
   Y (aG .nB i {aF:=b,aO:=c,aD:=w,ao:=a}):=by
 have h:=et.yS (aj m) (src:=bO .aF) (dst:=bO .ao)
  (by simp) .oq .nB rfl (aa i {aO:=c,aD:=w}) a 0 b
 rw [Si] at h
 exact via h
def rG (b c w a:H):=2*min w b+2+(if w=b then 2*min a c+2 else 0)
def i7 (c b w a:H):=decide (w=c∧a=b)
lemma Gm (w a:H) (z b:H0):
  (next (Sc (aj m)))^[rG i.aD i.ao w a]
   (Y (aG .nB i {aF:=z,aO:=b,aD:=w,ao:=a}))=
   Y (aG (.mz (i7 i.aD i.ao w a)) i {aF:=z,aO:=b,aD:=w,ao:=a}):=by
  let s : cn := {aF:=z,aO:=b,aD:=w,ao:=a}
  have c := d3.g2 (aj m) (ng m) .nB .tn qz
    rfl (fun _ => rfl) (aa i s) w i.aD rfl rfl rfl
  by_cases h : w = i.aD
  · rw [show compare w i.aD = .eq by simp [h], show qz .eq = .qO from rfl] at c
    have f := d3.g2 (aj m) (yM m) .qO .kR wj
      rfl (fun _ => rfl) (aa i s) a i.ao rfl rfl rfl
    simpa [rG,h,i7,wj,Nat.compare_eq_eq,aG,s] using a4 c f
  · have d : qz (compare w i.aD) = .mz false := by
      cases e : compare w i.aD <;> simp_all [qz]
    rw [d] at c
    simpa [rG,h,i7,aG,s] using c
lemma F7 (c:Bool) (w a:H) (z b:H0):
  (next (Sc (aj m)))^[a+1] (Y (aG (.mz c) i {aF:=z,aO:=b,aD:=w,ao:=a}))=
   Y (aG (.nK c) i {aF:=z,aO:=b,aD:=w}):=by
 have h:=a9.da (aj m) (bO .ao) (.mz c) (.nK c)
  rfl (aa i {aF:=z,aO:=b,aD:=w,ao:=a})
 change Run ((af a).length+1) _ _ _ _ at h
 rw [show (af a).length=a by simp [af]] at h
 exact via h
lemma Mt (b:Bool) (d:qZ5) (a c:H0):
  (next (Sc (aj m)))^[d.length+1+(al d).length]
   (Y (aG (.nK b) i {aF:=al d++a,aO:=c,aD:=d.length}))=
   Y (aG (oQ b) i {aF:=a,aO:=c,buf:=et.aU b (al d) []}):=by
 exact via (et.Mv (aj m) (wX m) b (.nK b)
  (.uN b) (oQ b) rfl rfl (aa i {aO:=c}) d a [])
def tx (b c w a d:H):=
 1+(w+1)+(a+1)+rG b c w a+(a+1)+(w+1+d)
lemma wC{w:H}(a:H) (p:a3 w) (b c:H0):
  (next (Sc (aj m)))^[tx i.aD i.ao w a (al (aB p)).length]
   (Y (aG .dC i {aF:=fa a p++b,aO:=c}))=
   Y (aG (oQ (i7 i.aD i.ao w a)) i
    {aF:=b,aO:=c,buf:=et.aU (i7 i.aD i.ao w a) (al (aB p)) []}):=by
 let d:=aB p
 have e:d.length=w:=by simp [d,aB]
 have k:(next (Sc (aj m)))^[1]
   (Y (aG .dC i {aF:=fa a p++b,aO:=c}))=
   Y (aG .p0 i {aF:=a0 w++(a0 a++(al d++b)),aO:=c}):=by
  have j:(a0 w).head?.isSome=true:=by
   cases w<;>simp [a0,af,Sg]
  simp [next,aG,cfg,Sc,aj,Sd,an,aa,j,fa,Sh,d]
 have g:=Ns i w (a0 a++(al d++b)) c
 have l:=Nr i w a (al d++b) c
 have h:=Gm i w a (al d++b) c
 have n:=F7 i (i7 i.aD i.ao w a) w a (al d++b) c
 have f:=Mt i (i7 i.aD i.ao w a) d b c
 rw [e] at f
 exact a4 (a4 (a4 (a4 (a4 k g) l) h) n) f
lemma Fu{w:H}(a:H) (p:a3 w):
  tx i.aD i.ao w a (al (aB p)).length<=5*(fa a p).length:=by
 unfold fa tx rG
 simp only [Su,bJ.k5]
 split<;>omega
abbrev ir:=Σ w:H,H×a3 w
def pL (c:ir):=al (aB c.2.2)
def vA (c:ir):=fa c.2.1 c.2.2
def ef (a:List ir):=a.flatMap vA
def lJ (w a:H) (c:ir):=i7 w a c.1 c.2.1
def result (w a:H) (b:List ir):=(b.find? (lJ w a)).map pL
def cQ (b a:H):List ir->H
 | []=>1
 | c::cs=>tx b a c.1 c.2.1 (pL c).length+
  if i7 b a c.1 c.2.1 then (pL c).length+1+((ef cs).length+1)
  else cQ b a cs
def ip:Option (H0)->ak
 | some _=>.hit
 | none=>.x4
lemma Im (c a b:H0):
  (next (Sc (aj m)))^[c.length+1+(a.length+1)]
   (Y (aG .rl i {aF:=a,aO:=b,buf:=c.reverse}))=
   Y (aG .hit i {aO:=c++b}):=by
 let t:cn:={aF:=a,aO:=c++b}
 have d:=et.ks (aj m) (src:=bO .iS) (dst:=bO .aO)
  (by simp) .rl .f0 rfl (aa i {aF:=a,aO:=b}) c.reverse b
 rw [SL,SN] at d
 have e:=a9.da (aj m) (bO .aF) .f0 .hit rfl (aa i t)
 exact a4 (via (v:=aa i t) d) (via e)
lemma kH (d:List ir) (b:H0):
  (next (Sc (aj m)))^[cQ i.aD i.ao d]
   (Y (aG .dC i {aF:=ef d,aO:=b}))=
   Y (aG (ip (result i.aD i.ao d)) i
    {aO:=(result i.aD i.ao d).getD []++b}):=by
 induction d with
 | nil=>simp [cQ,ef,result,ip,aG,next,cfg,Sc,aj,Sd,an,aa]
 | cons c d ih=>
  rcases c with⟨w,a,p⟩
  have h:=wC i a p (ef d) b
  cases e:i7 i.aD i.ao w a with
  | false=>
   simp only [e,oQ,et.aU,SC,if_false] at h
   simpa [cQ,result,List.find?_cons,lJ,ef,vA,pL,e] using a4 h ih
  | true=>
   simp only [e,oQ,et.aU,if_true,Sj] at h
   have f:=Im i (al (aB p)) (ef d) b
   simpa [cQ,result,List.find?_cons,lJ,ef,vA,pL,e,ip] using a4 h f
lemma yy (b:List ir):cQ i.aD i.ao b<=6*(ef b).length+2:=by
 induction b with
 | nil=>simp [cQ,ef]
 | cons c b ih=>
  rcases c with⟨w,a,p⟩
  have e:=Fu i a p
  have d:(al (aB p)).length<=(fa a p).length:=by simp [fa];omega
  change _<=6*(fa a p++ef b).length+2
  rw [Su]
  simp only [cQ,pL]
  split<;>omega
def xX (c b:H) (a:List ir):=2*(ef a).length+2+cQ c b a
lemma Lf (b:List ir) (c:i.aw=ef b) (a:H0):
  (next (aC m).step)^[xX i.aD i.ao b] (Y (aG .aA i {aO:=a}))=
   Y (aG (ip (result i.aD i.ao b)) i {aO:=(result i.aD i.ao b).getD []++a}):=by
 have h:=hY i a
 rw [c] at h
 exact a4 h (kH i b a)
def Lg (b:List ir) (c:i.aw=ef b) (a:H0):
  Sa (aC m).step (aG .aA i {aO:=a})
   (Y (aG (ip (result i.aD i.ao b)) i {aO:=(result i.aD i.ao b).getD []++a}))
   (8*i.aw.length+4) where
 steps:=xX i.aD i.ao b
 evals_in_steps:=Lf i b c a
 steps_le_m:=by
  rw [c,xX]
  have h:=yy i b
  omega
def m9 (r:Σ w:H,List (a3 w)):List ir:=
 St fun a:Z r.2.length=>⟨r.1,a.val,r.2[a.val]⟩
def a5 (a:bP.c2):=a.flatMap m9
lemma Oc (r:Σ w:H,List (a3 w)):ef (m9 r)=b0.kC r:=by
 simp only [ef,m9,List.flatMap_def,Uk,SI,vA,
  b0.kC]
lemma Pt (a:bP.c2):ef (a5 a)=b0.cC a:=by
 induction a with
 | nil=>rfl
 | cons r rs ih=>
  change ef (m9 r++a5 rs)=b0.kC r++b0.cC rs
  rw [ef,TY]
  change ef (m9 r)++ef (a5 rs)=_
  rw [Oc,ih]
lemma NP{w a:H}(e:bP.c2) (p:a3 w)
  (b:bP.dh? a w e=Y p):
  result w a (a5 e)=Y (al (aB p)):=by
 induction e with
 | nil=>simp [bP.dh?] at b
 | cons row cB ih=>
    rcases row with ⟨d,ps⟩
    change ((m9 ⟨d,ps⟩ ++ a5 cB).find? (lJ w a)).map _ = _
    rw [List.find?_append]
    by_cases h : d=w
    · subst d
      simp only [bP.dh?] at b
      obtain ⟨ha,rfl⟩ := List.getElem?_eq_some_iff.mp b
      have f : (m9 ⟨w,ps⟩).find? (lJ w a) = Y ⟨w,a,ps[a]⟩ := by
        apply List.find?_ofFn_eq_some.mpr
        refine ⟨by simp [lJ,i7],⟨⟨a,ha⟩,rfl,?_⟩⟩
        intro j hj
        simp [lJ,i7,Nat.ne_of_lt hj]
      rw [f]
      rfl
    · have g : (m9 ⟨d,ps⟩).find? (lJ w a) = none := by
        apply List.find?_eq_none.mpr
        intro c hc
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        simp [lJ,i7,h]
      rw [g]
      exact ih (by simpa [bP.dh?,h] using b)
def pX{m:H}(c a:H) (d:bP.c2) (b:qZ1 (Z m)):Input m:=
 ⟨b0.cC d,c,a,b⟩
def Du{m w a:H}(b:bP.c2) (p:a3 w)
  (h:bP.dh? a w b=Y p) (e:qZ1 (Z m)) (d:H0):
  Sa (aC m).step
   (aG .aA (pX w a b e) {aO:=d})
   (Y (aG .hit (pX w a b e) {aO:=al (aB p)++d}))
   (8*(b0.cC b).length+4):=by
 let c:=pX w a b e
 have z:=Lg c (a5 b) (Pt b).symm d
 have f:result c.aD c.ao (a5 b)=Y (al (aB p)):=NP b p h
 rw [f] at z
 exact z
def z1{m w a:H}{K L:Type}[DecidableEq K]
  (f:ah m ≃ K) (M:L->ay K L) (d:ak->L)
  (h:∀ pc,pc≠.hit->M (d pc)=bW.bd f d (aj m pc))
  (e:bP.c2) (p:a3 w) (i:bP.dh? a w e=Y p)
  (g:qZ1 (Z m)) (b:H0):
  let c:=pX w a e g
  Sa (Sc M) (cfg (d .aA) ((aa c {aO:=b})∘f.symm))
   (Y (cfg (d .hit) ((aa c {aO:=al (aB p)++b})∘f.symm)))
   (8*(b0.cC e).length+4):=
 bW.eY f d (aj m) M .hit rfl h _ _ rfl
  (Du e p i g b)
end f9
end
section
namespace oL
open Turing Computability
open a7 (aQ ay af aL an)
open bf (cfg)
open bJ (al a0)
open f8 (aq)
open ch (aB bS jH)
open b3 (next)
inductive bb where
 | source | cU | rev | g4 | result | cV | aO deriving DecidableEq
instance:Fintype bb where
 elems:={.source,.cU,.rev,.g4,.result,.cV,.aO}
 complete x:=by cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
inductive ak where
 | cX | ec | cW | a6 | jY | clear | dO | ag deriving DecidableEq
instance:Fintype ak where
 elems:={.cX,.ec,.cW,.a6,.jY,.clear,.dO,.ag}
 complete x:=by cases x<;>simp
private def yj:Z 4 ↪ bb:=⟨![.g4,.cU,.cV,.result],by decide⟩
def gS (m:H):f8.bU (ah m):=yj.trans SR
def ax{b:Type}(m:H) (a:ak->b):ak->ay (ah m) b
 | .cX=>ck.c6 (.inl .source) (an (a .ec)) fun s=>
  .push (.inl .rev) (fun _=>s) (an (a .cX))
 | .ec=>.pop (.inl .rev) (fun _ s=>s.isSome) (.branch id
  (.push (.inl .source) (fun _=>.comma) (.push (.inl .aO) (fun _=>.comma) (an (a .cW))))
  (an (a .ag)))
 | .cW=>.peek (.inl .rev) (fun _ s=>decide (s=Y aL)) (.branch id
  (.pop (.inl .rev) (fun _ _=>false)
   (.push (.inl .source) (fun _=>aL) (.push (.inl .g4) (fun _=>aL) (an (a .cW)))))
  (an (a .a6)))
 | .a6=>bJ.lr (gS m) (a .a6) (a .jY)
 | .jY=>bJ.de (gS m) (a .jY) (a .clear)
 | .clear=>a9.bR (.inl .g4) (a .clear) (a .dO)
 | .dO=>cy.bB (.inl .result) (.inl .aO) (a .dO) (a .ec)
 | .ag=>.halt
def cI{m:H}{a:Type}(M:a->ay (ah m) a) (b:ak->a):=
 ∀ l,l≠.ag->M (b l)=ax m b l
def aa{m:H}(source d b:H0) (x y:H) (a:H0)
  (c:qZ1 (Z m)):qZ1 (ah m)
 | .inl .source=>source | .inl .cU=>d | .inl .rev=>b
 | .inl .g4=>af x | .inl .result=>af y | .inl .cV=>[]
 | .inl .aO=>a | .inr i=>c i
def aW{m Λ}(d:Λ) (source e b:H0) (x y:H) (a:H0)
 (c:qZ1 (Z m)):=cfg d (aa source e b x y a c)
section Bank
variable{m:H}(source cU rev:H0) (x y:H) (out:H0)
 (ai:qZ1 (Z m))
@[simp] private lemma QS:aa source cU rev x y out ai (.inl .source)=source:=rfl
@[simp] private lemma xm:aa source cU rev x y out ai (.inl .rev)=rev:=rfl
@[simp] private lemma IG:aa source cU rev x y out ai (.inl .g4)=af x:=rfl
@[simp] private lemma QP:aa source cU rev x y out ai (.inl .result)=af y:=rfl
@[simp] private lemma A8:aa source cU rev x y out ai (.inl .aO)=out:=rfl
@[simp] private lemma RM (w:H0):Sb (aa source cU rev x y out ai)
  (.inl .source) w=aa w cU rev x y out ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
@[simp] private lemma yF (w:H0):Sb (aa source cU rev x y out ai)
  (.inl .rev) w=aa source cU w x y out ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
@[simp] private lemma u0 (w:H0):Sb (aa source cU rev x y out ai)
  (.inl .aO) w=aa source cU rev x y w ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
@[simp] private lemma Dg (z:H):Sb (aa source cU rev x y out ai)
  (.inl .g4) (af z)=aa source cU rev z y out ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
@[simp] private lemma OH (z:H):Sb (aa source cU rev x y out ai)
  (.inl .result) (af z)=aa source cU rev x z out ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
private lemma uQ:aq (gS m) (aa source [] rev 0 0 out ai)
  (af x) cU [] (af y)=aa source cU rev x y out ai:=by
 funext k;rcases k with s | i;cases s<;>rfl;rfl
end Bank
private lemma a4{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
def c0 (a:qZ5):=a.flatMap fun x=>.comma::af x
private lemma sh (a:qZ5):(al a).reverse=c0 a.reverse:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [ih,c0,a0,af]
private lemma ot (a:H) (b:H0):af a++aL::b=af (a+1)++b:=by
 unfold af
 rw [SE,Sh]
 rfl
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ)
 (ok:cI M ab) (ai:qZ1 (Z m))
include ok in
private lemma rk (source d a c:H0):
  (next (Sc M))^[source.length+1] (Y (aW (ab .cX) source d a 0 0 c ai))=
   Y (aW (ab .ec) [] d (source.reverse++a) 0 0 c ai):=by
 induction source generalizing a with
 | nil=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
 | cons z zs ih=>
  have h:next (Sc M) (Y (aW (ab .cX) (z::zs) d a 0 0 c ai))=
    Y (aW (ab .cX) zs d (z::a) 0 0 c ai):=by
   cases z with
   | bit b=>cases b<;>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
   | _=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
  rw [Sl,Se,h,ih]
  simp
include ok in
private lemma qP (x:H) (c:qZ5) (a:H) (source d b:H0):
  (next (Sc M))^[x+1]
   (Y (aW (ab .cW) source d (af x++c0 c) a 0 b ai))=
   Y (aW (ab .a6) (af x++source) d (c0 c) (a+x) 0 b ai):=by
 induction x generalizing a source with
 | zero=>cases c<;>simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,c0]
 | succ x ih=>
  have h:next (Sc M)
    (Y (aW (ab .cW) source d (af (x+1)++c0 c) a 0 b ai))=
    Y (aW (ab .cW) (aL::source) d (af x++c0 c) (a+1) 0 b ai):=by
   simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,Sg]
   exact Dg (aL::source) d (af x++c0 c) a 0 b ai (a+1)
  rw [Se,h,ih,ot,show a+1+x=a+(x+1) by omega]
def jj (a:qZ5) (x:H):=2*((al (a.take x)).length+bS a x)+2
include ok in
private lemma yl (a:qZ5) (x:H) (d:x<a.length) (source c b:H0):
  (next (Sc M))^[jj a x]
   (Y (aW (ab .a6) source (al a) c x 0 b ai))=
   Y (aW (ab .clear) source (al a) c x (bS a x) b ai):=by
 have h:=bJ.sg M (gS m) (ab .a6) (ab .jY) (ab .clear)
  (ok .a6 (by decide)) (ok .jY (by decide)) (aa source [] c 0 0 b ai) a x d 0
 have e:bS a x=a[x]:=by simp [bS,d]
 rw [uQ,uQ,Si] at h
 simpa only [aW,jj,e,f8.cfg,cfg] using h
include ok in
private lemma mB (source c b a:H0) (x y:H):
  (next (Sc M))^[x+1] (Y (aW (ab .clear) source c b x y a ai))=
   Y (aW (ab .dO) source c b 0 y a ai):=by
 have h:=a9.da M (.inl .g4) (ab .clear) (ab .dO)
  (ok .clear (by decide)) (aa source c b x y a ai)
 simp only [IG,af,Sn] at h
 rw [show ([]:H0)=af 0 from rfl,Dg] at h
 simpa only [aW,cfg,a9.aG] using h
include ok in
private lemma y6 (source c b a:H0) (y:H):
  (next (Sc M))^[y+1] (Y (aW (ab .dO) source c b 0 y a ai))=
   Y (aW (ab .ec) source c b 0 0 (af y++a) ai):=by
 induction y generalizing a with
 | zero=>simp [aW,next,cfg,Sc,ok .dO (by decide),ax,cy.bB,
   a7.de,Sd,an,af]
 | succ y ih=>
  have h:next (Sc M) (Y (aW (ab .dO) source c b 0 (y+1) a ai))=
    Y (aW (ab .dO) source c b 0 y (aL::a) ai):=by
   simp [aW,next,cfg,Sc,ok .dO (by decide),ax,cy.bB,
    a7.de,Sd,an,af,Sg]
   change Sb (Sb (aa source c b 0 (y+1) a ai)
    (.inl .result) (af y)) (.inl .aO) (aL::a)=_
   rw [OH,u0]
  rw [Se,h,ih,ot]
def gy (a:qZ5) (x:H):=((1+(x+1))+jj a x)+(x+1)+(bS a x+1)
def fj (a b:qZ5):=(a.map (gy b)).sum+1
include ok in
private lemma rh (c b:qZ5) (f:∀ x∈c,x<b.length) (source a:H0):
  (next (Sc M))^[fj c b]
   (Y (aW (ab .ec) source (al b) (c0 c) 0 0 a ai))=
   Y (aW (ab .ag) (al c.reverse++source) (al b) [] 0 0
    (al (jH c.reverse b)++a) ai):=by
 induction c generalizing source a with
 | nil=>simp [fj,c0,jH,aW,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
 | cons x c ih=>
  have l:=f x (by simp)
  have k:∀ x∈c,x<b.length:=fun x h=>f x (by simp [h])
  have j:(next (Sc M))^[1]
    (Y (aW (ab .ec) source (al b) (c0 (x::c)) 0 0 a ai))=
    Y (aW (ab .cW) (.comma::source) (al b) (af x++c0 c) 0 0 (.comma::a) ai):=by
   simp [aW,c0,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
  have d:=qP M ab ok ai x c 0 (.comma::source) (al b) (.comma::a)
  simp only [Si] at d
  have i:=yl M ab ok ai b x l (af x++.comma::source) (c0 c) (.comma::a)
  have e:=mB M ab ok ai (af x++.comma::source) (al b) (c0 c) (.comma::a) x (bS b x)
  have m:=y6 M ab ok ai (af x++.comma::source) (al b) (c0 c) (.comma::a) (bS b x)
  have g:=ih k (af x++.comma::source) (af (bS b x)++.comma::a)
  have h:=a4 (a4 (a4 (a4 (a4 j d) i) e) m) g
  simpa [fj,gy,a0,jH,Sh,SH] using h
def bt (a b:qZ5):=(al a).length+1+fj a.reverse b
include ok in
lemma Gq (b c:qZ5) (d:∀ x∈b,x<c.length) (a:H0):
  (next (Sc M))^[bt b c]
   (Y (aW (ab .cX) (al b) (al c) [] 0 0 a ai))=
   Y (aW (ab .ag) (al b) (al c) [] 0 0 (al (jH b c)++a) ai):=by
 have h₁:=rk M ab ok ai (al b) (al c) [] a
 rw [Sj,sh] at h₁
 have h₂:=rh M ab ok ai b.reverse c (fun x h=>d x (List.mem_reverse.mp h)) [] a
 simp only [SN,Sj] at h₂
 exact a4 h₁ h₂
lemma Nl (a:qZ5) (x:H) (b:x<a.length):jj a x<=2*(al a).length:=by
 have split:a.take x++a[x]::a.drop (x+1)=a:=by
  rw [<-Tb b,TK]
 have h:=congrArg (fun l=>(al l).length) split
 simp only [bJ.oa,bJ.jk,
  Su,bJ.k5] at h
 simp only [jj,bS,List.getElem?_eq_getElem b,Tx]
 omega
private lemma sx (n:H) (b a:qZ5) (f:a.length=n) (g:∀ y∈a,y<n)
  (d:∀ x∈b,x<n):fj b a≤b.length*(2*(al a).length+3*n+4)+1:=by
 induction b with
 | nil=>simp [fj]
 | cons x b ih=>
  have h:=d x (by simp)
  have c:x<a.length:=f ▸ h
  have j:bS a x<n:=by
   simpa [bS,c] using g a[x] (List.getElem_mem ..)
  have i:=Nl a x c
  have e:=ih (fun z hz=>d z (by simp [hz]))
  simp only [fj,SG,Tr,Sl,Us,Vp] at e ⊢
  unfold gy at e ⊢
  omega
lemma PK{n:H}(a b:qZ3 n):bt (aB a) (aB b)<=2*n^3+4*n^2+4*n+2:=by
 have c (τ:qZ3 n):∀ x∈aB τ,x<n:=by
  intro x hx;rw [aB,Va] at hx;obtain⟨i,rfl⟩:=hx;exact (τ i).isLt
 have h:=sx n (aB a).reverse (aB b) (by simp [aB]) (c b)
  (fun x hx=>c a x (List.mem_reverse.mp hx))
 rw [SL,show (aB a).length=n by simp [aB]] at h
 have d:=b0.eC a
 have e:=b0.eC b
 unfold bt
 calc
  _<=n^2+1+(n*(2*n^2+3*n+4)+1):=by nlinarith
  _=_:=by ring
abbrev aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .source
 k₁:=.inl .aO
 Γ _:=aQ
 Λ:=ak
 main:=.cX
 σ:=Bool
 initialState:=false
 m:=ax m id
def yb{n:H}(b c:qZ3 n) (a:H0) (d:qZ1 (Z m)):
  Sa (aC m).step
   (aW ak.cX (al (aB b)) (al (aB c)) [] 0 0 a d)
   (Y (aW ak.ag (al (aB b)) (al (aB c)) [] 0 0 (al (aB (b.trans c))++a) d))
   (2*n^3+4*n^2+4*n+2) where
 steps:=bt (aB b) (aB c)
 evals_in_steps:=by
  change (next (Sc (ax m id)))^[bt (aB b) (aB c)]
   (Y (aW ak.cX (al (aB b)) (al (aB c)) [] 0 0 a d))=_
  have h:=Gq (ax m id) id (fun _ _=>rfl) d (aB b) (aB c) (by
   intro x hx;rw [aB,Va] at hx;obtain⟨i,rfl⟩:=hx
   simp only [aB,TI];exact (b i).isLt) a
  rw [ch.Gp] at h
  exact h
 steps_le_m:=PK b c
end oL
end
section
namespace fR
open Turing Computability
open a7 (aQ ay aL af an)
abbrev ah (m:H):=Option (Option (Option (Option (Z m))))
abbrev count{m:H}:ah m:=none
abbrev eG{m:H}:ah m:=Y none
abbrev fx{m:H}:ah m:=Y (Y none)
abbrev aO{m:H}:ah m:=Y (Y (Y none))
inductive ak where
 | nx | ez (RA:Bool) | cd | bA | ag
 deriving DecidableEq,Fintype
def fX{m:H}{b:Type}(a:ak->b):ak->ay (ah m) b
 | .nx=>.push aO (fun _=>.comma) (an (a (.ez false)))
 | .ez c9=>
  .pop count (fun _ s=>s.isSome) (.branch id
   (.pop count (fun _ s=>s.isSome) (.branch id
     (.push eG (fun _=>aL) (an (a (.ez true))))
     (.push fx (fun _=>.bit true) (an (a .cd)))))
   (if c9 then .push fx (fun _=>.bit false) (an (a .cd))
    else an (a .bA)))
 | .cd=>a7.de count eG (a .cd) (a (.ez false)) false
 | .bA=>.peek fx (fun _ s=>s.isSome) (.branch id
  (.pop fx (fun _ s=>decide (s=Y (.bit true))) (.push aO .bit (an (a .bA))))
  (an (a .ag)))
 | .ag=>.halt
private def a5{m:H}(c q b a:H0) (d:qZ1 (Z m)):qZ1 (ah m)
 | none=>c
 | some none=>q
 | some (some none)=>b
 | some (some (some none))=>a
 | some (some (some (some i)))=>d i
section ox
variable{m:H}(c q bs out xs:H0) (aV:qZ1 (Z m))
@[simp] private lemma QF:a5 c q bs out aV count=c:=rfl
@[simp] private lemma QH:a5 c q bs out aV eG=q:=rfl
@[simp] private lemma QE:a5 c q bs out aV fx=bs:=rfl
@[simp] private lemma QG:a5 c q bs out aV aO=out:=rfl
@[simp] private lemma RD:Sb (a5 c q bs out aV) count xs=a5 xs q bs out aV:=by
 funext k;rcases k with _ | (_ | (_ | (_ | i)))<;>rfl
@[simp] private lemma RF:Sb (a5 c q bs out aV) eG xs=a5 c xs bs out aV:=by
 funext k;rcases k with _ | (_ | (_ | (_ | i)))<;>rfl
@[simp] private lemma RB:Sb (a5 c q bs out aV) fx xs=a5 c q xs out aV:=by
 funext k;rcases k with _ | (_ | (_ | (_ | i)))<;>rfl
@[simp] private lemma RE:Sb (a5 c q bs out aV) aO xs=a5 c q bs xs aV:=by
 funext k;rcases k with _ | (_ | (_ | (_ | i)))<;>rfl
end ox
abbrev Cfg (m:H) (a:Type):=Uf (fun _:ah m=>aQ) a Bool
def aG{m:H}{b:Type}(d:ak->b) (p:ak) (c q:H) (f:List Bool)
  (a:H0) (e:qZ1 (Z m)):Cfg m b:=
 ⟨Y (d p),false,a5 (af c) (af q) (f.map .bit) a e⟩
abbrev next{m:H}{a:Type}(M:a->ay (ah m) a) (x:Option (Cfg m a)):=x.bind (Sc M)
def cI{m:H}{a:Type}(M:a->ay (ah m) a) (b:ak->a):Prop:=
 ∀ p,p≠.ag->M (b p)=fX b p
section Caller
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ)
 (ok:cI M ab) (aV:qZ1 (Z m))
include ok in
lemma Mm (b:Bool) (c q:H) (d:List Bool) (a:H0):
  next M (Y (aG ab (.ez b) (c+2) q d a aV))=
   Y (aG ab (.ez true) c (q+1) d a aV):=by
 simp [next,Sc,aG,ok _ (by simp:ak.ez b≠.ag),fX,
  Sd,an,af,Sg]
include ok in
lemma Ic (a c:Bool) (h:a=true∨c=true) (q:H)
  (d:List Bool) (b:H0):
  next M (Y (aG ab (.ez c) a.toNat q d b aV))=
   Y (aG ab .cd 0 q (a::d) b aV):=by
 have e (x:Bool):=ok (.ez x) (by simp)
 cases a<;>cases c<;>simp_all [next,Sc,aG,fX,Sd,
  an,af,Sg]
include ok in
lemma I2 (q acc:H) (a c:Bool) (h:q≠0∨a=true∨c=true)
  (d:List Bool) (b:H0):
  (next M)^[q+1] (Y (aG ab (.ez c) (2*q+a.toNat) acc d b aV))=
   Y (aG ab .cd 0 (acc+q) (a::d) b aV):=by
 induction q generalizing acc c with
 | zero=>simpa using Ic M ab ok aV a c (by simpa using h) acc d b
 | succ q ih=>
  rw [Se,show 2*(q+1)+a.toNat=(2*q+a.toNat)+2 by omega,
   Mm M ab ok aV,ih _ true (Vt (Vt rfl)),show acc+1+q=acc+(q+1) by omega]
include ok in
lemma LB (q c:H) (d:List Bool) (a:H0):
  (next M)^[q+1] (Y (aG ab .cd c q d a aV))=
   Y (aG ab (.ez false) (c+q) 0 d a aV):=by
 have b (x y:H):next M (Y (aG ab .cd x (y+1) d a aV))=
   Y (aG ab .cd (x+1) y d a aV):=by
  simp [next,Sc,aG,ok _ (by decide:ak.cd≠.ag),fX,
   a7.de,Sd,an,af,Sg]
 induction q generalizing c with
 | zero=>
  simp [next,Sc,aG,ok _ (by decide:ak.cd≠.ag),fX,
   a7.de,Sd,an,af]
 | succ q ih=>rw [Se,b,ih,show c+1+q=c+(q+1) by omega]
include ok in
private lemma nG (q:H) (b:Bool) (h:q≠0∨b=true)
  (c:List Bool) (a:H0):
  (next M)^[2*q+2] (Y (aG ab (.ez false) (2*q+b.toNat) 0 c a aV))=
   Y (aG ab (.ez false) q 0 (b::c) a aV):=by
 rw [show 2*q+2=(q+1)+(q+1) by omega,Sf,
  I2 M ab ok aV q 0 b false (h.imp_right Or.inl),Si,
  LB M ab ok aV,Si]
end Caller
def m0:PosNum->H
 | .one=>2
 | .bit0 p | .bit1 p=>m0 p+(2*(p:H)+2)
def pH:Num->H
 | .zero=>0
 | .pos p=>m0 p
def a0 (n:H):List Γ':=(encodeNat n).map .bit++[.comma]
def c5 (n:H):=1+pH (n:Num)+1+((encodeNat n).length+1)
private lemma a4{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
section Caller
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ)
 (ok:cI M ab) (aV:qZ1 (Z m))
include ok in
lemma Gd (p:PosNum) (b:List Bool) (a:H0):
  (next M)^[m0 p] (Y (aG ab (.ez false) (p:H) 0 b a aV))=
   Y (aG ab (.ez false) 0 0 ((encodePosNum p).reverse++b) a aV):=by
 induction p generalizing b with
 | one=>exact nG M ab ok aV 0 true (Vt rfl) b a
 | bit0 p ih=>
  have c:(p:H)≠0:=(PosNum.to_nat_pos p).ne'
  rw [m0,Sf,UN,
   show (p:H)+p=2*(p:H)+false.toNat by simp [two_mul],
   nG M ab ok aV _ false (Or.inl c),ih]
  simp [encodePosNum,Sh]
 | bit1 p ih=>
  rw [m0,Sf,UO,
   show ((p:H)+p)+1=2*(p:H)+true.toNat by simp [two_mul],
   nG M ab ok aV _ true (Vt rfl),ih]
  simp [encodePosNum,Sh]
include ok in
lemma Gc (n:H) (a:H0):
  (next M)^[pH (n:Num)] (Y (aG ab (.ez false) n 0 [] a aV))=
   Y (aG ab (.ez false) 0 0 (encodeNat n).reverse a aV):=by
 have b (x:Num):(next M)^[pH x]
   (Y (aG ab (.ez false) (x:H) 0 [] a aV))=
   Y (aG ab (.ez false) 0 0 (encodeNum x).reverse a aV):=by
  cases x with
  | zero=>rfl
  | pos p=>simpa only [pH,Num.cast_pos,encodeNum,Sj] using Gd M ab ok aV p [] a
 simpa only [encodeNat,Vc] using b (n:Num)
include ok in
lemma Hy (c:List Bool) (a:H0):
  (next M)^[c.length+1] (Y (aG ab .bA 0 0 c a aV))=
   Y (aG ab .ag 0 0 [] (c.reverse.map .bit++a) aV):=by
 have d (b:Bool) (tail:List Bool) (xs:H0):
   next M (Y (aG ab .bA 0 0 (b::tail) xs aV))=
   Y (aG ab .bA 0 0 tail (.bit b::xs) aV):=by
  cases b<;>simp [next,aG,Sc,ok _ (by decide:ak.bA≠.ag),fX,Sd,an]
 induction c generalizing a with
 | nil=>simp [next,aG,Sc,ok _ (by decide:ak.bA≠.ag),fX,Sd,an]
 | cons b c ih=>
  rw [Sl,Se,d,ih]
  simp [Sh]
include ok in
lemma wz (n:H) (d:H0):
  (next M)^[c5 n] (Y (aG ab .nx n 0 [] d aV))=
   Y (aG ab .ag 0 0 [] (a0 n++d) aV):=by
 have g:(next M)^[1] (Y (aG ab .nx n 0 [] d aV))=
   Y (aG ab (.ez false) n 0 [] (.comma::d) aV):=by
  simp [next,aG,Sc,ok _ (by decide:ak.nx≠.ag),fX,Sd,an]
 have e:(next M)^[1] (Y (aG ab (.ez false) 0 0 (encodeNat n).reverse (.comma::d) aV))=
   Y (aG ab .bA 0 0 (encodeNat n).reverse (.comma::d) aV):=by
  simp [next,aG,Sc,ok _ (by decide:ak.ez false≠.ag),fX,Sd,an,af]
 have a:=a4 (f:=next M) (i:=1) g (Gc M ab ok aV n (.comma::d))
 have b:=a4 (j:=1) a e
 have c:=a4 b (Hy M ab ok aV (encodeNat n).reverse (.comma::d))
 simpa only [c5,a0,SL,SN,Sh,
  SV] using c
end Caller
lemma MG (p:PosNum):m0 p<=2*(p:H)+2*(encodePosNum p).length:=by
 induction p with
 | one=>decide
 | bit0 p ih=>simp only [m0,UN,encodePosNum,Sl];omega
 | bit1 p ih=>simp only [m0,UO,encodePosNum,Sl];omega
lemma h8 (n:H):c5 n<=2*n+3*(encodeNat n).length+3:=by
 have a (x:Num):pH x<=2*(x:H)+2*(encodeNum x).length:=by
  cases x with
  | zero=>decide
  | pos p=>exact MG p
 have h:pH (n:Num)<=2*n+2*(encodeNat n).length:=by
  simpa only [encodeNat,Vc] using a (n:Num)
 unfold c5
 omega
end fR
end
section
namespace zo
open Computability
open ch
open hF
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
lemma MF (p:PosNum):(encodePosNum p).length<=(p:H):=by
 induction p with
 | one=>decide
 | bit0 p ih=>
  have:=PosNum.to_nat_pos p
  simp only [encodePosNum,Sl,UN]
  omega
 | bit1 p ih=>
  simp only [encodePosNum,Sl,UO]
  omega
lemma Ez (n:H):(encodeNat n).length<=n:=by
 have h (x:Num):(encodeNum x).length<=(x:H):=by
  cases x with
  | zero=>decide
  | pos p=>exact MF p
 exact (h (n:Num)).trans_eq (Vc n)
end zo
end
section
namespace oI
open Turing Computability
open a7 (aQ ay af aL an)
open bf (cfg)
open bJ (al a0)
open b3 (next)
abbrev ah (m:H):=fR.ah (m+2)
abbrev src{m:H}:ah m:=Y (Y (Y (Y 0)))
abbrev rev{m:H}:ah m:=Y (Y (Y (Y 1)))
abbrev count{m:H}:ah m:=fR.count
abbrev aO{m:H}:ah m:=fR.aO
inductive ak where
 | cX | ec | cW | aB (l:fR.ak) | ag
 deriving DecidableEq,Fintype
def q9:fR.ak->ak
 | .ag=>.ec
 | l=>.aB l
def ax{b:Type}(m:H) (a:ak->b):ak->ay (ah m) b
 | .cX=>ck.c6 src (an (a .ec)) fun s=>
  .push rev (fun _=>s) (an (a .cX))
 | .ec=>.pop rev (fun _ s=>s.isSome) (.branch id
  (.push src (fun _=>.comma) (an (a .cW))) (an (a .ag)))
 | .cW=>.peek rev (fun _ s=>decide (s=Y aL)) (.branch id
  (.pop rev (fun _ _=>false)
   (.push src (fun _=>aL) (.push count (fun _=>aL) (an (a .cW)))))
  (an (a (.aB .nx))))
 | .aB l=>fR.fX (fun s=>a (q9 s)) l
 | .ag=>.halt
def cI{m:H}{a:Type}(M:a->ay (ah m) a) (b:ak->a):=
 ∀ l,l≠.ag->M (b l)=ax m b l
def aU{m:H}(source b:H0) (a:Z (m+2)->H0) (i:Z (m+2)):=
 if i=0 then source else if i=1 then b else a i
def aa{m:H}(c:H) (source d b:H0)
  (a:Z (m+2)->H0):qZ1 (ah m)
 | none=>af c
 | some none | some (some none)=>[]
 | some (some (some none))=>b
 | some (some (some (some i)))=>aU source d a i
def aW{m Λ}(d:Λ) (c:H) (source e b:H0) (a:Z (m+2)->H0):=
 cfg d (aa c source e b a)
section Bank
variable{m:H}(c:H) (source dg out:H0) (base:Z (m+2)->H0)
@[simp] private lemma A9:aa c source dg out base src=source:=by simp [aa,aU]
@[simp] private lemma xm:aa c source dg out base rev=dg:=by simp [aa,aU]
@[simp] private lemma QJ:aa c source dg out base count=af c:=rfl
@[simp] private lemma Dk (w:H0):Sb (aa c source dg out base) src w=
  aa c w dg out base:=by
 funext i
 rcases i with _ | (_ | (_ | (_ | i)))<;>try rfl
 by_cases h:i=0
 · subst i;simp [aa,aU,src]
 · simp [aa,aU,src,h]
@[simp] private lemma yF (w:H0):Sb (aa c source dg out base) rev w=
  aa c source w out base:=by
 funext i
 rcases i with _ | (_ | (_ | (_ | i)))<;>try rfl
 by_cases h:i=1
 · subst i;simp [aa,aU,rev]
 · simp [aa,aU,rev,h]
@[simp] private lemma OF (d:H):Sb (aa c source dg out base) count (af d)=
  aa d source dg out base:=by
 funext i
 rcases i with _ | (_ | (_ | (_ | i)))<;>rfl
@[simp] private lemma MU:Sb (aa c source dg out base) count (aL::af c)=
  aa (c+1) source dg out base:=by
 exact OF c source dg out base (c+1)
end Bank
private lemma a4{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
def c0 (a:qZ5):=a.flatMap fun x=>.comma::af x
private lemma sh (a:qZ5):(al a).reverse=c0 a.reverse:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [ih,c0,a0,af]
private lemma ot (a:H) (b:H0):af a++aL::b=af (a+1)++b:=by
 unfold af
 rw [SE,Sh]
 rfl
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ)
 (ok:cI M ab) (base:Z (m+2)->H0)
include ok in
private lemma yx (x:H) (source b a:H0):
  (next (Sc M))^[fR.c5 x]
   (Y (aW (ab (.aB .nx)) x source b a base))=
   Y (aW (ab .ec) 0 source b (fR.a0 x++a) base):=by
 have e:fR.cI M (fun s=>ab (q9 s)):=by
  intro l hl
  cases l<;>first | exact ok (.aB _) (by simp) | contradiction
 have d (p:fR.ak) (c:H) (a:H0):
   fR.aG (fun s=>ab (q9 s)) p c 0 [] a
    (aU source b base)=aW (ab (q9 p)) c source b a base:=by
  unfold fR.aG aW cfg
  congr 1
  funext i
  rcases i with _ | (_ | (_ | (_ | i)))<;>rfl
 have h:=fR.wz M (fun s=>ab (q9 s)) e
  (aU source b base) x a
 rw [d,d] at h
 exact h
include ok in
private lemma rk (source c a:H0):
  (next (Sc M))^[source.length+1] (Y (aW (ab .cX) 0 source c a base))=
   Y (aW (ab .ec) 0 [] (source.reverse++c) a base):=by
 induction source generalizing c with
 | nil=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
 | cons z zs ih=>
  have h:next (Sc M) (Y (aW (ab .cX) 0 (z::zs) c a base))=
    Y (aW (ab .cX) 0 zs (z::c) a base):=by
   cases z with
   | bit b=>cases b<;>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
   | _=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
  rw [Sl,Se,h,ih]
  simp
include ok in
private lemma qP (x:H) (c:qZ5) (a:H) (source b:H0):
  (next (Sc M))^[x+1]
   (Y (aW (ab .cW) a source (af x++c0 c) b base))=
   Y (aW (ab (.aB .nx)) (a+x) (af x++source) (c0 c) b base):=by
 induction x generalizing a source with
 | zero=>cases c<;>simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,c0]
 | succ x ih=>
  have h:next (Sc M)
    (Y (aW (ab .cW) a source (af (x+1)++c0 c) b base))=
    Y (aW (ab .cW) (a+1) (aL::source) (af x++c0 c) b base):=by
   simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,Sg]
   exact MU a (aL::source) (af x++c0 c) b base
  rw [Se,h,ih,ot,show a+1+x=a+(x+1) by omega]
def gy (x:H):=1+(x+1)+fR.c5 x
def fj (a:qZ5):=(a.map gy).sum+1
include ok in
private lemma rh (b:qZ5) (source a:H0):
  (next (Sc M))^[fj b]
   (Y (aW (ab .ec) 0 source (c0 b) a base))=
   Y (aW (ab .ag) 0 (al b.reverse++source) []
    (b.reverse.flatMap fR.a0++a) base):=by
 induction b generalizing source a with
 | nil=>simp [fj,c0,aW,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
 | cons x xs ih=>
  have g:(next (Sc M))^[1]
    (Y (aW (ab .ec) 0 source (c0 (x::xs)) a base))=
    Y (aW (ab .cW) 0 (.comma::source) (af x++c0 xs) a base):=by
   simp [c0,aW,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
  have d:=qP M ab ok base x xs 0 (.comma::source) a
  simp only [Si] at d
  have c:=yx M ab ok base x (af x++.comma::source) (c0 xs) a
  have e:=ih (af x++.comma::source) (fR.a0 x++a)
  have f:=a4 (a4 (a4 g d) c) e
  simpa [fj,gy,a0,Sh,SH] using f
def bt (a:qZ5):=(al a).length+1+fj a.reverse
include ok in
lemma Nf (b:qZ5) (a:H0):
  (next (Sc M))^[bt b] (Y (aW (ab .cX) 0 (al b) [] a base))=
   Y (aW (ab .ag) 0 (al b) []
    (b.flatMap fR.a0++a) base):=by
 have h₁:=rk M ab ok base (al b) [] a
 rw [Sj,sh] at h₁
 have h₂:=rh M ab ok base b.reverse [] a
 simp only [SN,Sj] at h₂
 exact a4 h₁ h₂
private lemma sx (a:qZ5):fj a<=6*a.sum+5*a.length+1:=by
 induction a with
 | nil=>simp [fj]
 | cons x a ih=>
  have h:=fR.h8 x
  have b:=zo.Ez x
  simp only [fj,SG,Tr,Sl] at ih ⊢
  unfold gy at ih ⊢
  omega
lemma mb (a:qZ5):bt a<=7*(al a).length+2:=by
 have h:=sx a.reverse
 simp only [List.sum_reverse,SL] at h
 unfold bt
 rw [b0.Nu]
 omega
abbrev aC (m:H):FinTM2 where
 K:=ah m
 k₀:=src
 k₁:=aO
 Γ _:=aQ
 Λ:=ak
 main:=.cX
 σ:=Bool
 initialState:=false
 m:=ax m id
def yi (c:qZ5) (b:H0) (a:Z (m+2)->H0):
  Sa (aC m).step (aW ak.cX 0 (al c) [] b a)
   (Y (aW ak.ag 0 (al c) [] (c.flatMap fR.a0++b) a))
   (7*(al c).length+2):=
 ⟨⟨_,Nf (ax m id) id (fun _ _=>rfl) a c b⟩,mb c⟩
def yb{n:H}(c:qZ3 n) (b:H0)
  (a:Z (m+2)->H0):
  Sa (aC m).step
   (aW ak.cX 0 (al (ch.aB c)) [] b a)
   (Y (aW ak.ag 0 (al (ch.aB c)) []
    ((ch.aB c).flatMap
     OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeNatural++b) a)) (7*n^2+2):=by
 have h:=yi (ch.aB c) b a
 refine{h with steps_le_m:=h.steps_le_m.trans ?_}
 exact TN (SD _ (b0.eC c)) _
end oI
end
section
namespace dn
open zu
open Turing Computability
open a7 (aQ ay af)
open bf (cfg)
open bJ (al)
open ch (aB)
open cS (a3 bx)
open bP (c2 e3 dh? dk j1)
open b0 (cC)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (encodeNatural)
open b3 (next)
inductive bb where
 | aw | bD | i6 | m7 | mD | kh
 | aF | aD | ao | tmp | iS | kx
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aw,.bD,.i6,.m7,.mD,.kh,.aF,.aD,.ao,.tmp,.iS,.kx}
 complete s:=by cases s<;>simp
abbrev ly:=f9.ak
abbrev y9:=oL.ak
abbrev zd:=oI.ak
def Ld:f9.ah 0->bb
 | .inl .aw=>.aw | .inl .aF=>.aF | .inl .aO=>.m7
 | .inl .m5=>.bD | .inl .kx=>.kx | .inl .aD=>.aD
 | .inl .ao=>.ao | .inl .tmp=>.tmp | .inl .iS=>.iS | .inr i=>i.elim0
def BW:f9.ah 0 ↪ bb:=⟨Ld,by decide⟩
def Go:oL.ah 0->bb
 | .inl .source=>.i6 | .inl .cU=>.m7 | .inl .aO=>.mD
 | .inl .rev=>.aF | .inl .g4=>.aD | .inl .result=>.ao | .inl .cV=>.tmp
 | .inr i=>i.elim0
def Ad:oL.ah 0 ↪ bb:=⟨Go,by decide⟩
def HJ:oI.ah 0->bb
 | none=>.aD | some none=>.ao | some (some none)=>.tmp | some (some (some none))=>.kh
 | some (some (some (some i)))=>![.mD,.aF] i
def AM:oI.ah 0 ↪ bb:=⟨HJ,by decide⟩
inductive aN where
 | dh (q:ly) | jH (q:y9) | bA (q:zd)
 | o4 | tG | tB | tF | tA | ag
 deriving DecidableEq,Fintype
def BV:ly->aN | .hit=>.jH .cX | q=>.dh q
def Ac:y9->aN | .ag=>.bA .cX | q=>.jH q
def AL:zd->aN | .ag=>.o4 | q=>.bA q
def aj:aN->ay bb aN
 | .dh q=>cm.bd BW BV (f9.aj 0 q)
 | .jH q=>cm.bd Ad Ac (oL.ax 0 id q)
 | .bA q=>cm.bd AM AL (oI.ax 0 id q)
 | .o4=>a9.bR .aw .o4 .tG
 | .tG=>a9.bR .bD .tG .tB
 | .tB=>a9.bR .i6 .tB .tF
 | .tF=>a9.bR .m7 .tF .tA
 | .tA=>a9.bR .mD .tA .ag
 | .ag=>.halt
def aC:FinTM2 where
 K:=bb
 k₀:=.aw
 k₁:=.kh
 Γ _:=aQ
 Λ:=aN
 main:=.dh .aA
 σ:=Bool
 initialState:=false
 m:=aj
def aa (n:H) (b d e c a:H0):qZ1 bb
 | .aw=>b | .bD=>af n | .i6=>d | .m7=>e
 | .mD=>c | .kh=>a | _=>[]
def kh{n:H}(a:a3 n):=(aB a).flatMap encodeNatural
abbrev du{n:H}(a:a3 n):=al (aB a)
abbrev aY{n:H}(a:c2) (b:a3 n):=aa n (cC a) (du b) [] [] []
abbrev aO (a:H0):=aa 0 [] [] [] [] a
abbrev ah:=bb
abbrev aH:=aN.dh .aA
abbrev bT:=aN.ag
abbrev kJ:=bb.aw
abbrev gD:=bb.bD
abbrev xP:=bb.i6
abbrev Ey:=bb.kh
abbrev rB (n:H) (a b:H0):=aa n a b [] [] []
abbrev x7:=aO
def Nj{n:H}(a:c2) (c b:a3 n) (d:dh? 0 n a=Y b):
  Sa aC.step (cfg (.dh .aA) (aY a c))
   (Y (cfg (.jH .cX) (aa n (cC a) (du c) (du b) [] []))) (8*(cC a).length+4):=by
 have h:=f9.Du (m:=0) a b d Ta []
 simp only [Sj] at h
 exact w5 BW BV h
def Ge{n:H}(c b:a3 n) (a:H0):
  Sa aC.step (cfg (.jH .cX) (aa n a (du c) (du b) [] []))
   (Y (cfg (.bA .cX) (aa n a (du c) (du b) (du (c.trans b)) []))) (2*n^3+4*n^2+4*n+2):=by
 have h:=oL.yb (m:=0) c b [] Ta
 simp only [Sj] at h
 exact w5 Ad Ac h
def Qu{n:H}(d c:a3 n) (a:H0):
  let b:=d.trans c
  Sa aC.step (cfg (.bA .cX) (aa n a (du d) (du c) (du b) []))
   (Y (cfg .o4 (aa n a (du d) (du c) (du b) (kh b)))) (7*n^2+2):=by
 let b:=d.trans c
 have h:=oI.yb (m:=0) b [] (fun _=>[])
 simp only [Sj] at h
 exact w5 AM AL h
def bK:List (bb×aN):=
 [(.aw,.o4),(.bD,.tG),(.i6,.tB),(.m7,.tF),(.mD,.tA)]
def PJ{n:H}(d c:a3 n) (a f:H0):
  Sa aC.step
   (cfg aN.o4 (aa n a (du d) (du c) (du (d.trans c)) f))
   (Y (cfg .ag (aO f))) (a.length+n+3*n^2+5):=by
 let b:=aa n a (du d) (du c) (du (d.trans c)) f
 have h:a9.kL aj .ag bK:=⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
 have e:=a9.n6 aj .ag bK h b
 have g:a9.g0 bK b=aO f:=by funext i;cases i<;>rfl
 rw [g] at e
 refine⟨⟨_,e⟩,(a9.nH bK b).trans ?_⟩
 simp only [a9.bH,bK,SG,Vk,Tr,List.sum_nil,b,aa,af,Sn]
 have k:=b0.eC d
 have l:=b0.eC c
 have j:=b0.eC (d.trans c)
 simp only [du]
 omega
def bH (n L:H):=9*L+2*n^3+14*n^2+5*n+13
def JA{n:H}(g:c2) (e d:a3 n) (h:dh? 0 n g=Y d):
  Sa aC.step (cfg (.dh .aA) (aY g e))
   (Y (cfg .ag (aO (kh (e.trans d))))) (bH n (cC g).length):=by
 let a:=Nj g e d h
 let b:=Sp aC.step _ _ _ _ _ a (Ge e d _)
 let c:=Sp aC.step _ _ _ _ _ b (Qu e d _)
 let f:=Sp aC.step _ _ _ _ _ c (PJ e d _ _)
 refine⟨⟨_,f.evals_in_steps⟩,f.steps_le_m.trans ?_⟩
 unfold bH
 omega
def mN (n:H):=bH n ((n+2)^4)
def xj{n:H}(A:bx n) (a:e3 n) (d:a3 n):
  let t:=dk A a (n+1) le_rfl
  Sa aC.step (cfg (.dh .aA) (aY t d))
   (Y (cfg .ag (aO (kh (d.trans (j1 A a)))))) (mN n):=by
 let t:=dk A a (n+1) le_rfl
 have c:dh? 0 n t=Y (j1 A a):=by
  rw [bP.CN]
  exact bP.rJ A a (n+1) le_rfl 0 n (by omega) (by omega)
 let b:=JA t d (j1 A a) c
 refine⟨⟨_,b.evals_in_steps⟩,b.steps_le_m.trans ?_⟩
 unfold mN bH
 have h:=b0.A6 A a
 dsimp only [t]
 omega
noncomputable def dt:qZ6:=
 let x:=TA (R:=H)
 9*(x+2)^4+2*x^3+14*x^2+5*x+13
lemma k4 (n:H):dt.eval n=mN n:=by simp [dt,mN,bH]
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Tolerance Input)
open hF (dz dy)
end dn
end
section
namespace zA
open Computability Turing
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open bf (cfg)
open b0 (cC)
open bJ (al)
def Gn (a:Tolerance) (g:Input):
  let b:=eL.qT a.val.num.natAbs a.val.den g
  Sa dn.aC.step
   (cfg dn.aH
    (dn.rB g.1 (cC b) (al (bV.iB g))))
   (Y (cfg dn.bT
    (dn.x7 ((eL.mX a g).flatMap encodeNatural))))
   (dn.mN g.1):=
 dn.xj (eL.gT g)
  (eL.Bl a.val.num.natAbs a.val.den g) (bV.jS g)
end zA
end
section
namespace qk
open Computability
def iE (a:H) (b:Bool):H:=a+a+b.toNat
def mG (a:List Bool):H:=a.foldl iE 0
lemma At (a:List Bool) (b:Bool):
  mG (a++[b])=iE (mG a) b:=by
 simp [mG,List.foldl_append]
lemma G6 (p:PosNum):
  mG (encodePosNum p).reverse=(p:H):=by
 induction p with
 | one=>rfl
 | bit0 p ih=>
  simp only [encodePosNum,Ul,At,ih,UN]
  rfl
 | bit1 p ih=>
  simp only [encodePosNum,Ul,At,ih,UO]
  rfl
lemma G5 (u:Num):
  mG (encodeNum u).reverse=(u:H):=by
 cases u with
 | zero=>rfl
 | pos p=>exact G6 p
lemma Au (n:H):mG (encodeNat n).reverse=n:=
 (G5 (n:Num)).trans (Vc n)
def l1 (a:H):List Bool->qZ5
 | []=>[]
 | b::bs=>a::l1 (iE a b) bs
lemma Pn (a:H) (c:List Bool):
  (l1 a c).sum+a+c.count true=c.foldl iE a:=by
 induction c generalizing a with
 | nil=>simp [l1]
 | cons b bs ih=>
  have h:=ih (iE a b)
  cases b<;>simp [l1,iE] at h ⊢<;>omega
lemma ML (n:H):
  (l1 0 (encodeNat n).reverse).sum<=n:=by
 have h:=Pn 0 (encodeNat n).reverse
 change _=mG (encodeNat n).reverse at h
 rw [Au] at h
 omega
def dY (a:H->Bool->H) (c:H):List Bool->H
 | []=>0
 | b::bs=>a c b+dY a (iE c b) bs
lemma Qs (f:H->Bool->H) (c d:H)
  (g:∀ v b,f v b≤c*v+d) (a:H) (e:List Bool):
  dY f a e<=c*(l1 a e).sum+d*e.length:=by
 induction e generalizing a with
 | nil=>simp [dY,l1]
 | cons b bs ih=>
  have h:=SJ (g a b) (ih (iE a b))
  simpa only [dY,l1,Tr,Sl,Nat.mul_add,
   Vq,SH,TC,Sk] using h
lemma Qr (a:H->Bool->H) (c d:H)
  (e:∀ v b,a v b≤c*v+d) (n:H):
  dY a 0 (encodeNat n).reverse<=c*n+d*(encodeNat n).length:=by
 calc
  _<=c*(l1 0 (encodeNat n).reverse).sum+d*(encodeNat n).reverse.length:=
   Qs a c d e _ _
  _<=_:=by
   rw [SL]
   exact TN (SD c (ML n)) _
end qk
end
section
namespace sX
open Computability Turing qk
abbrev aQ:=Tw
abbrev ah:=a7.ah 2
abbrev iZ:ah:=Y (Y 0)
def aU (a b:H0) (i:Z 2):H0:=
 if i=0 then a else b
@[simp] private lemma No (c a xs bm:H0):
 a7.d6 c a (aU xs bm) iZ=xs:=rfl
@[simp] private lemma Qv (c a xs ys bm:H0):
  Sb (a7.d6 c a (aU xs bm)) iZ ys=
   a7.d6 c a (aU ys bm):=by
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · by_cases h : i = 0
    · subst i
      rfl
    · have hne : (Y (Y i) : ah) ≠ iZ := by simpa [iZ] using h
      rw [Ss hne]
      simp [a7.d6, aU, h]
def lM (v:H) (a:Bool):H:=3*v+3
end sX
end
section
namespace qo
open Computability Turing qk a7
open sX (lM)
private def mQ:Option aQ->Bool
 | some (.bit _)=>true
 | _=>false
def ll{K b:Type}(c:K) (a:Bool->b) (d bad:b):ay K b:=
 .peek c (fun _ s=>s.isNone) (.branch id (an d)
  (.peek c (fun _ s=>mQ s) (.branch id
   (.pop c (fun _ s=>decide (s=Y (.bit true)))
    (.branch id (an (a true)) (an (a false))))
   (an bad))))
variable{m:H}{Λ:Type}
def gj (b:Λ) (d:Z m) (v:H) (c:H0) (a:qZ1 (Z m)):
  Uf (fun _:ah m=>aQ) Λ Bool:=
 fU b (af v) [] (Sb a d c)
@[simp] private lemma No (c a xs:H0) (aq:qZ1 (Z m)) (d:Z m):
  d6 c a (Sb aq d xs) (Y (Y d))=xs:=by
 simp [d6]
@[simp] private lemma Qv (c a xs ys:H0)
  (aq:qZ1 (Z m)) (d:Z m):
  Sb (d6 c a (Sb aq d xs)) (Y (Y d)) ys=
   d6 c a (Sb aq d ys):=by
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · by_cases h : i = d
    · subst i
      simp [d6]
    · have hh : (Y (Y i) : ah m) ≠ Y (Y d) := by simpa using h
      simp [Ss, hh, h, d6]
variable (M:Λ->ay (ah m) Λ) (d:Z m)
 (a6 ag bad:Λ) (dbl aJ:Bool->Λ)
 (jO:M a6=ll (Y (Y d)) dbl ag bad)
 (py:∀ b,M (dbl b)=ph none (Y none) (dbl b) (aJ b))
 (lP:∀ b,M (aJ b)=de none (Y none) (aJ b) a6 b)
include jO in
lemma yN (b:Bool) (c:H0) (v:H) (a:qZ1 (Z m)):
  Sc M (gj a6 d v (.bit b::c) a)=
   Y (gj (dbl b) d v c a):=by
 cases b<;>simp [gj,fU,Sc,jO,ll,Sd,mQ,an]
include jO in
lemma Pf (v:H) (a:qZ1 (Z m)):
  Sc M (gj a6 d v [] a)=Y (gj ag d v [] a):=by
 simp [gj,fU,Sc,jO,ll,Sd,an]
include py lP in
lemma nG (b:Bool) (c:H0) (v:H) (a:qZ1 (Z m)):
  (gf M)^[3*v+2] (Y (gj (dbl b) d v c a))=
   Y (gj a6 d (iE v b) c a):=by
 rw [show iE v b=2*v+b.toNat by rw [iE,two_mul]]
 exact Fb M (dbl b) (aJ b) a6 b (py b) (lP b) v
  (Sb a d c)
include jO py lP in
lemma E5 (c:List Bool) (v:H) (a:qZ1 (Z m)):
  (gf M)^[dY lM v c+1]
    (Y (gj a6 d v (c.map .bit) a))=
   Y (gj ag d (c.foldl iE v) [] a):=by
 induction c generalizing v with
 | nil=>exact Pf M d a6 ag bad dbl jO v a
 | cons b bs ih=>
  have e:dY lM v (b::bs)+1=
    (dY lM (iE v b) bs+1)+((3*v+2)+1):=by
   simp only [dY,lM]
   omega
  rw [e,Sf,Se (gf M) (3*v+2)]
  change (gf M)^[dY lM (iE v b) bs+1]
   ((gf M)^[3*v+2] (Sc M (gj a6 d v (.bit b::bs.map .bit) a)))=_
  rw [yN M d a6 ag bad dbl jO,
   nG M d a6 dbl aJ py lP,ih]
  rfl
include jO py lP in
lemma E4 (n:H) (a:qZ1 (Z m)):
  (gf M)^[dY lM 0 (encodeNat n).reverse+1]
    (Y (gj a6 d 0 ((encodeNat n).map .bit).reverse a))=
   Y (gj ag d n [] a):=by
 have h:=E5 M d a6 ag bad dbl aJ jO py lP
  (encodeNat n).reverse 0 a
 change _=Y (gj ag d (mG (encodeNat n).reverse) [] a) at h
 rw [Au,Ve] at h
 exact h
end qo
end
section
namespace sY
open Computability Turing
inductive iM where
 | n2 | pb | p5 deriving DecidableEq
instance:Fintype iM where
 elems:={.n2,.pb,.p5}
 complete x:=by cases x<;>simp
abbrev aQ:=Tw
def d6 (aY:H0) (a:qZ1 iM):Option iM->H0
 | none=>aY
 | some f=>a f
@[simp] private lemma Ry (aY jN):d6 aY jN none=aY:=rfl
@[simp] private lemma yk (aY jN f):d6 aY jN (Y f)=jN f:=rfl
@[simp] private lemma RZ (aY jN xs):
  Sb (d6 aY jN) none xs=d6 xs jN:=by
 funext k
 cases k<;>rfl
@[simp] private lemma y5 (aY jN f xs):
  Sb (d6 aY jN) (Y f) xs=
   d6 aY (Sb jN f xs):=by
 funext k
 cases k with
 | none=>rfl
  | some g =>
    by_cases h : g = f
    · subst g
      simp
    · simp [Ss, h]
def mM (a:List Bool) (b:H0):H0:=
 a.map .bit++.comma::b
def rp (a b n:List Bool) (c:H0):H0:=
 mM a (mM b (mM n c))
end sY
end
section
namespace e6
open Computability Turing
open a7 (af d6 fU gf ph de)
open cy (oh bB)
open qo (ll)
open sY (rp mM)
abbrev aQ:=Tw
abbrev iM:=sY.iM
abbrev ah:=a7.ah 4
abbrev k9:ah:=Y (Y 0)
abbrev iZ:ah:=Y (Y 1)
abbrev mT:ah:=Y (Y 2)
abbrev mH:ah:=Y (Y 3)
inductive ak where
 | aF (f:iM) | a6 (f:iM)
 | tR (f:iM) (b:Bool) | aJ (f:iM) (b:Bool)
 | sE | sD | kg | jT
 deriving DecidableEq,Fintype
def wY:iM->ak
 | .n2=>.sE
 | .pb=>.sD
 | .p5=>.kg
def aj:ak->a7.ay ah ak
 | .aF f=>oh k9 iZ (.aF f) (.a6 f) .jT
 | .a6 f=>ll iZ (.tR f) (wY f) .jT
 | .tR f b=>ph none (Y none) (.tR f b) (.aJ f b)
 | .aJ f b=>de none (Y none) (.aJ f b) (.a6 f) b
 | .sE=>bB none mT .sE (.aF .pb)
 | .sD=>bB none mH .sD (.aF .p5)
 | .kg | .jT=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=k9
 k₁:=none
 Γ _:=aQ
 Λ:=ak
 main:=.aF .n2
 σ:=Bool
 initialState:=false
 m:=aj
def aa (aY c:H0) (a b:H) (i:Z 4):H0:=
 match i.val with
 | 0=>aY
 | 1=>c
 | 2=>af a
 | _=>af b
def aG (c:ak) (aY d:H0) (v a b:H):aC.Cfg:=
 fU c (af v) [] (aa aY d a b)
abbrev next (c:Option aC.Cfg):=c.bind aC.step
private lemma seq{p q r:aC.Cfg}{i j:H}
  (h₁:next^[i] (Y p)=Y q) (h₂:next^[j] (Y q)=Y r):
  next^[i+j] (Y p)=Y r:=by
 rw [Sk i j,Sf,h₁,h₂]
lemma CY (c:ak) (aY d:H0) (a b:H):
  cy.aG c (d6 [] [] (aa [] [] a b))
   k9 iZ aY d=aG c aY d 0 a b:=by
 unfold cy.aG aG fU
 congr 1
 funext s
 rcases s with _ | (_ | i)
 · rfl
 · rfl
 · fin_cases i<;>rfl
private lemma gj (d:ak) (c e:H0) (v a b:H):
  qo.gj d (1:Z 4) v e (aa c [] a b)=
   aG d c e v a b:=by
 unfold qo.gj aG fU
 congr 1
 funext s
 rcases s with _ | (_ | i)
 · rfl
 · rfl
 · fin_cases i<;>rfl
lemma Ca (c:ak) (d:H0) (v a b:H):
  cy.aG c (d6 [] [] (aa d [] 0 b)) none mT
   (af v) (af a)=aG c d [] v a b:=by
 unfold cy.aG aG fU
 congr 1
 funext s
 rcases s with _ | (_ | i)
 · rfl
 · rfl
 · fin_cases i<;>rfl
lemma Av (c:ak) (d:H0) (v a b:H):
  cy.aG c (d6 [] [] (aa d [] a 0)) none mH
   (af v) (af b)=aG c d [] v a b:=by
 unfold cy.aG aG fU
 congr 1
 funext s
 rcases s with _ | (_ | i)
 · rfl
 · rfl
 · fin_cases i<;>rfl
def gy (x:H):=
 ((encodeNat x).length+1)+
  (qk.dY sX.lM 0 (encodeNat x).reverse+1)
lemma yA (f:iM) (x:H) (c:H0) (a b:H):
  next^[gy x] (Y (aG (.aF f) (mM (encodeNat x) c) [] 0 a b))=
   Y (aG (wY f) c [] x a b):=by
 have d:=cy.H8 aj (d6 [] [] (aa [] [] a b))
  (aY:=k9) (acc:=iZ) (aF:=.aF f) (cq:=.a6 f)
  (bad:=.jT) (by decide) rfl (encodeNat x) c []
 rw [CY,Sj,CY] at d
 have e:=qo.E4 aj (1:Z 4)
  (.a6 f) (wY f) .jT (.tR f) (.aJ f)
  rfl (fun _=>rfl) (fun _=>rfl) x (aa c [] a b)
 rw [gj,gj] at e
 exact seq d e
lemma Oi (v b:H) (a:H0):
  next^[v+1] (Y (aG .sE a [] v 0 b))=
   Y (aG (.aF .pb) a [] 0 v b):=by
 have h:=cy.ks aj (d6 [] [] (aa a [] 0 b))
  (source:=none) (a8:=mT) (cd:=.sE)
  (bT:=.aF .pb) (by decide) rfl v 0
 simp only [Si] at h
 change _=Y (cy.aG _ _ _ _ (af 0) (af v)) at h
 rw [Ca,Ca] at h
 exact h
lemma Oh (a v:H) (b:H0):
  next^[v+1] (Y (aG .sD b [] v a 0))=
   Y (aG (.aF .p5) b [] 0 a v):=by
 have h:=cy.ks aj (d6 [] [] (aa b [] a 0))
  (source:=none) (a8:=mH) (cd:=.sD)
  (bT:=.aF .p5) (by decide) rfl v 0
 simp only [Si] at h
 change _=Y (cy.aG _ _ _ _ (af 0) (af v)) at h
 rw [Av,Av] at h
 exact h
lemma Kp (a:H0):
  initList aC a=aG (.aF .n2) a [] 0 0 0:=by
 unfold initList aG fU
 congr 1
 funext s
 rcases s with _ | (_ | i)
 · rfl
 · rfl
 · fin_cases i<;>rfl
def uA (a b n:H):H:=gy a+(a+1)+gy b+(b+1)+gy n
lemma LQ (a b n:H) (c:H0):
  next^[uA a b n] (Y (initList aC
   (rp (encodeNat a) (encodeNat b) (encodeNat n) c)))=
   Y (aG .kg c [] n a b):=by
 let d:=mM (encodeNat n) c
 let e:=mM (encodeNat b) d
 rw [Kp]
 exact seq (seq (seq (seq (yA .n2 a e 0 0) (Oi a 0 e))
  (yA .pb b d a 0)) (Oh a b d))
  (yA .p5 n c a b)
lemma w9 (x:H):gy x<=3*x+4*(encodeNat x).length+2:=by
 have h:=qk.Qr sX.lM
  3 3 (fun _ _=>le_rfl) x
 unfold gy
 omega
lemma LP (a b n:H):
  uA a b n<=4*(a+b+n+(encodeNat a).length+(encodeNat b).length+(encodeNat n).length)+8:=by
 have d:=w9 a
 have c:=w9 b
 have e:=w9 n
 unfold uA
 omega
def LU (a b n:H) (c:H0):
  Sa aC.step (initList aC
   (rp (encodeNat a) (encodeNat b) (encodeNat n) c))
   (Y (aG .kg c [] n a b))
   (4*(a+b+n+(encodeNat a).length+(encodeNat b).length+(encodeNat n).length)+8) where
 steps:=uA a b n
 evals_in_steps:=LQ a b n c
 steps_le_m:=LP a b n
end e6
end
section
namespace oG
open Computability bX
def bH (a b n:H):H:=
 4*(a+b+n)+
  4*((encodeNat a).length+(encodeNat b).length+(encodeNat n).length)+9
noncomputable def nW (a b:H):qZ6:=
 SW (4*(a+b))+SW 8*TA
lemma EV (a b:H){n:H}(c:qZ2 n):
  bH a b n<=4*(a+b)+8*(aE a b c).length:=by
 have e:=y2 a b c
 have d:=Jr a b c
 unfold bH
 omega
lemma EU (a b:H){n:H}(c:qZ2 n):
  bH a b n<=(nW a b).eval (aE a b c).length:=by
 simpa only [nW,Tc,TQ,
  TF,TR] using EV a b c
end oG
end
section
namespace zn
open Computability bX sY
lemma Jo (a b:H){n:H}(c:qZ2 n):
  rp (encodeNat a) (encodeNat b) (encodeNat n) (aS c)=aE a b c:=by
 simp [rp,mM,aE,encodeNatural,Sh]
end zn
end
section
namespace zq
open Computability Turing bX oG
open e6
def Ms (a b:H){n:H}(c:qZ2 n):
  Sa aC.step (initList aC (aE a b c))
   (Y (aG .kg (aS c) [] n a b))
   ((nW a b).eval (aE a b c).length):=by
 have h:=LU a b n (aS c)
 rw [zn.Jo] at h
 have d:4*(a+b+n+(encodeNat a).length+(encodeNat b).length+
   (encodeNat n).length)+8<=bH a b n:=by
  unfold bH
  omega
 exact{h with steps_le_m:=
  h.steps_le_m.trans (d.trans (EU a b c))}
end zq
end
section
namespace qn
open Computability Turing dV
open e6
variable{E Q:Type}[DecidableEq E] [Fintype E] [Fintype Q]
def aP (a:Q):ak->ak⊕Q
 | .kg=>.inr a
 | l=>.inl l
def qR (b:Q)
  (a:Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool):
  ak⊕Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool
 | .inl l=>dd (aP b) (aj l)
 | .inr q=>a q
def qQ (b:Q)
  (a:Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool):FinTM2 where
 K:=ah⊕E
 k₀:=.inl k9
 k₁:=.inl none
 Γ _:=aQ
 Λ:=ak⊕Q
 main:=.inl (.aF .n2)
 σ:=Bool
 initialState:=false
 m:=qR b a
omit [DecidableEq E] [Fintype E] [Fintype Q] in
lemma Gg (a:Q)
  (b:Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool)
  (l:ak) (h:l≠.kg):
  qR a b (aP a l)=dd (aP a) (aj l):=by
 cases l<;>simp_all [aP,qR]
lemma ry (b:Q)
  (c:Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool)
  (a:H0):
  initList (qQ b c) a=
   fB (aP b) (fun _=>[]) (initList aC a):=by
 unfold initList fB
 congr 1
 funext k
 cases k with
 | inl k=>
  by_cases d:k=k9
  · subst k;rfl
  · simp [qQ,aC,aq,d,Sum.elim]
 | inr k=>rfl
noncomputable def Jq (d:Q)
  (e:Q->SX (fun _:ah⊕E=>aQ) (ak⊕Q) Bool)
  (a b:H){n:H}(c:qZ2 n):
  Sa (qQ d e).step
   (initList (qQ d e) (bX.aE a b c))
   (Y (fB (aP d) (fun _=>[])
    (aG .kg (bX.aS c) [] n a b)))
   ((oG.nW a b).eval (bX.aE a b c).length):=by
 rw [ry]
 exact j5 (aP d) (fun _=>[]) aj (qR d e)
  .kg rfl (Gg d e) _ _ rfl
  (zq.Ms a b c)
end qn
end
section
namespace hJ
open Turing Computability
open a7 (ay aQ af aL an)
open bf (AddPorts cfg cJ)
open cy (bB)
open f8 (aq)
open b3 (next bI)
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
variable{K L:Type}[DecidableEq K]
private lemma s8 (M:L->ay K L) (p:AddPorts K) (b c e:L)
  (i:M b=cJ p b c) (g:M c=bB p.tmp p.src c e)
  (a:qZ1 K) (x d:H) (l:a p.src=af x) (m:a p.dst=af d)
  (j:a p.tmp=[]):(next (Sc M))^[2*x+2] (Y (cfg b a))=
   Y (cfg e (Sb a p.dst (af (d+x)))):=by
 have f:p.aq a (af x) (af d) []=a:=by
  funext k
  by_cases h₁:k=p.src
  · subst k;simp [l]
  by_cases h₂:k=p.dst
  · subst k;simp [m]
  by_cases h₃:k=p.tmp
  · subst k;simp [j]
  exact bf.lN p a _ _ _ h₁ h₂ h₃
 have h:p.aq a (af x) (af (d+x)) []=Sb a p.dst (af (d+x)):=by
  conv_rhs=>rw [<-f]
  simp
 simpa only [f,h] using bf.ke M p b c e i g a x d
inductive qh where
 | aA | c4 | take (i8:Bool) | add (i8:Bool) | aR (i8:Bool) | cd (i8:Bool)
 deriving DecidableEq,Fintype
abbrev sT (K:Type):=Z 4 ↪ K
private def fq (p:sT K) (a:Bool):AddPorts K:=
 {src:=p 0,dst:=p (if a then 2 else 1),tmp:=p 3
  sd:=p.injective.ne (by cases a<;>decide)
  ts:=p.injective.ne (by decide)
  td:=p.injective.ne (by cases a<;>decide)}
def qx (b:qh->L) (a:L) (c:Bool):=if c then a else b (.take true)
def o9 (p:sT K) (a:qh->L) (b:L):qh->ay K L
 | .aA=>cJ (fq p false) (a .aA) (a .c4)
 | .c4=>bB (p 3) (p 0) (a .c4) (a (.take false))
 | .take s=>.pop (p 1) (fun _ x=>x.isSome) (.branch id (an (a (.add s))) (an (a (.cd s))))
 | .add s=>cJ (fq p true) (a (.add s)) (a (.aR s))
 | .aR s=>bB (p 3) (p 0) (a (.aR s)) (a (.take s))
 | .cd s=>bB (p 2) (p 1) (a (.cd s)) (qx a b s)
def t4 (x y:H):=y*(2*x+3)+1+(y*x+1)
def pa (x:H):=(2*x+2)+t4 x x+t4 x (x*x)
lemma As (M:L->ay K L) (p:sT K) (a:qh->L) (c:L)
  (f:∀ s,M (a s)=o9 p a c s) (e:qZ1 K) (x:H):
  (next (Sc M))^[pa x] (Y (cfg (a .aA) (aq p e (af x) [] [] [])))=
   Y (cfg c (aq p e (af x) (af (x^3)) [] [])):=by
 let b:=fun (d z:H)=>aq p e (af x) (af d) (af z) []
 let q:=fun (l:L) d z=>Y (cfg l (b d z))
 have t:(next (Sc M))^[2*x+2] (q (a .aA) 0 0)=q (a (.take false)) x 0:=by
  have h:=s8 M (fq p false) (a .aA) (a .c4) (a (.take false))
   (f .aA) (f .c4) (b 0 0) x 0 (by simp [b,fq]) (by simp [b,fq]) (by simp [b,fq])
  simpa [q,b,fq] using h
 have k (s:Bool) (y:H):(next (Sc M))^[t4 x y] (q (a (.take s)) y 0)=
   q (qx a c s) (y*x) 0:=by
  have g (d z:H):next (Sc M) (q (a (.take s)) (d+1) z)=q (a (.add s)) d z:=by
   simp [q,b,next,cfg,Sc,f,o9,Sd,an,af,Sg]
  have r (z:H):next (Sc M) (q (a (.take s)) 0 z)=q (a (.cd s)) 0 z:=by
   simp [q,b,next,cfg,Sc,f,o9,Sd,an,af]
  have i (d z:H):(next (Sc M))^[2*x+2] (q (a (.add s)) d z)=
    q (a (.take s)) d (z+x):=by
   have h:=s8 M (fq p true) (a (.add s)) (a (.aR s)) (a (.take s))
    (f (.add s)) (f (.aR s)) (b d z) x z (by simp [b,fq]) (by simp [b,fq]) (by simp [b,fq])
   simpa [q,b,fq] using h
  have n (d z:H):(next (Sc M))^[d*(2*x+3)+1] (q (a (.take s)) d z)=
    q (a (.cd s)) 0 (z+d*x):=by
   induction d generalizing z with
   | zero=>simpa using r z
   | succ d ih=>
    have u:(d+1)*(2*x+3)+1=(d*(2*x+3)+1)+((2*x+2)+1):=by ring
    rw [u,Sf,Se _ (2*x+2),g,i,ih]
    congr 1;ring
  have m (d z:H):next (Sc M) (q (a (.cd s)) d (z+1))=q (a (.cd s)) (d+1) z:=by
   simp [q,b,next,cfg,Sc,f,o9,bB,a7.de,
    Sd,an,af,Sg]
  have o (d:H):next (Sc M) (q (a (.cd s)) d 0)=q (qx a c s) d 0:=by
   simp [q,b,next,cfg,Sc,f,o9,bB,a7.de,
    Sd,an,af]
  have cd (z d:H):(next (Sc M))^[z+1] (q (a (.cd s)) d z)=q (qx a c s) (d+z) 0:=by
   induction z generalizing d with
   | zero=>simpa using o d
   | succ z ih=>rw [Se,m,ih,show d+1+z=d+(z+1) by omega]
  have h:=n y 0
  rw [Si] at h
  simpa only [t4,Si] using seq h (cd (y*x) 0)
 have h:=seq (seq t (k false x)) (k true (x*x))
 have j:x*x*x=x^3:=by ring
 simpa only [pa,q,b,qx,SC,if_false,if_true,j,
  show af 0=[] from rfl] using h
inductive oy where
 | two | A0 | Dl deriving DecidableEq
def oy.aZ:oy->H | .two=>2 | .A0=>5 | .Dl=>7
def yf (k:K):H->ay K L->ay K L
 | 0,tail=>tail
 | n+1,tail=>.push k (fun _=>aL) (yf k n tail)
def tT (src a:K) (b:oy) (d c:L):ay K L:=
 .pop src (fun _ s=>s.isSome) (.branch id (yf a b.aZ (an d)) (an c))
lemma Ol (M:L->ay K L) (src a:K) (e:src≠a) (f:oy)
  (d c i:L) (k:M d=tT src a f d c)
  (j:M c=bB a src c i) (b:qZ1 K) (x:H):
  (next (Sc M))^[x+1+(x*f.aZ+1)] (Y (cfg d (bI b src a (af x) [])))=
   Y (cfg i (bI b src a (af (x*f.aZ)) [])):=by
 let q:=fun (l:L) n z=>Y (cfg l (bI b src a (af n) (af z)))
 have g (n z:H):next (Sc M) (q d (n+1) z)=q d n (z+f.aZ):=by
  cases f<;>simp [q,next,cfg,Sc,k,tT,oy.aZ,yf,Sd,
   an,af,Sg,cy.fK,
   cy.gM _ e,cy.gz _ e]
 have m (z:H):next (Sc M) (q d 0 z)=q c 0 z:=by
  simp [q,next,cfg,Sc,k,tT,Sd,an,af,cy.fK]
 have r (n z:H):(next (Sc M))^[n+1] (q d n z)=q c 0 (z+n*f.aZ):=by
  induction n generalizing z with
  | zero=>simpa using m z
  | succ n ih=>
   rw [Se,g,ih]
   congr 1;ring
 have o (n z:H):next (Sc M) (q c n (z+1))=q c (n+1) z:=by
  simp [q,next,cfg,Sc,j,bB,a7.de,Sd,
   an,af,Sg,cy.gM _ e,
   cy.gz _ e,cy.fK]
 have p (n:H):next (Sc M) (q c n 0)=q i n 0:=by
  simp [q,next,cfg,Sc,j,bB,a7.de,Sd,
   an,af,cy.gM _ e,cy.gz _ e]
 have cd (z n:H):(next (Sc M))^[z+1] (q c n z)=q i (n+z) 0:=by
  induction z generalizing n with
  | zero=>simpa using p n
  | succ z ih=>rw [Se,o,ih,show n+1+z=n+(z+1) by omega]
 have h:=r x 0
 rw [Si] at h
 simpa only [q,Si,show af 0=[] from rfl] using seq h (cd (x*f.aZ) 0)
inductive bb where
 | arg (den:Bool) | result (den:Bool) | dG | tmp
 deriving DecidableEq,Fintype
abbrev ah (m:H):=bb⊕Z m
abbrev mj (N : H) := Z N -> oy
inductive ak (N:H) where
 | hZ (den:Bool) (Do:qh) | b8 (idx:Z N) (aR:Bool) | ag
 deriving DecidableEq,Fintype
def K6 (s:Bool):Z 4 ↪ bb:=
 ⟨![.arg s,.result s,.dG,.tmp],by cases s<;>decide⟩
def qX (m:H) (s:Bool):sT (ah m):=
 (K6 s).trans (SR:bb ↪ bb⊕Z m)
def og{N:H}:(k:H)->k<=N->ak N
 | 0,_=>.ag
 | k+1,h=>.b8 ⟨k,h⟩ false
def aj{N:H}(a:mj N) (m:H):ak N->ay (ah m) (ak N)
 | .hZ s l=>o9 (qX m s) (.hZ s) (if s then og N le_rfl else .hZ true .aA) l
 | .b8 i false=>tT (.inl (.result true)) (.inl .dG) (a i) (.b8 i false) (.b8 i true)
 | .b8 i true=>bB (.inl .dG) (.inl (.result true)) (.b8 i true) (og i.val i.isLt.le)
 | .ag=>.halt
def aC{N:H}(a:mj N) (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl (.arg false)
 k₁:=.inl (.result false)
 Γ _:=aQ
 Λ:=ak N
 main:=.hZ false .aA
 σ:=Bool
 initialState:=false
 m:=aj a m
def aa{m:H}(a b x y:H) (c:qZ1 (Z m)):qZ1 (ah m)
 | .inl (.arg false)=>af a
 | .inl (.arg true)=>af b
 | .inl (.result false)=>af x
 | .inl (.result true)=>af y
 | .inl .dG | .inl .tmp=>[]
 | .inr i=>c i
lemma Aq{m:H}(a b x y:H) (c:qZ1 (Z m)):
  aq (qX m false) (aa a b 0 y c) (af a) (af x) [] []=aa a b x y c:=by
 funext k
 rcases k with (s | s | _ | _) | i<;>first | rfl | cases s<;>rfl
lemma Ar{m:H}(a b x y:H) (c:qZ1 (Z m)):
  aq (qX m true) (aa a b x 0 c) (af b) (af y) [] []=aa a b x y c:=by
 funext k
 rcases k with (s | s | _ | _) | i<;>first | rfl | cases s<;>rfl
lemma CW{m:H}(a b x y:H) (c:qZ1 (Z m)):
  bI (aa a b x 0 c) (.inl (.result true)) (.inl .dG) (af y) []=aa a b x y c:=by
 funext k
 rcases k with (s | s | _ | _) | i<;>first | rfl | cases s<;>rfl
def dG{N:H}(a:mj N):(k:H)->k<=N->H
 | 0,_=>1
 | k+1,h=>(a ⟨k,h⟩).aZ*dG a k (by omega)
def sF{N:H}(a:mj N):(k:H)->k<=N->H->H
 | 0,_,_=>0
 | k+1,h,x=>let y:=x*(a ⟨k,h⟩).aZ
  (x+1+(y+1))+sF a k (by omega) y
lemma Ek{m N:H}(d:mj N) (a b x:H) (c:qZ1 (Z m))
  (k:H) (e:k<=N) (y:H):
  (next (Sc (aj d m)))^[sF d k e y]
   (Y (cfg (og k e) (aa a b x y c)))=
   Y (cfg .ag (aa a b x (y*dG d k e) c)):=by
 induction k generalizing y with
 | zero=>simp [sF,og,dG]
 | succ k ih=>
  let i:Z N:=⟨k,e⟩
  have h:=Ol (aj d m) (.inl (.result true)) (.inl .dG) (by simp) (d i)
   (.b8 i false) (.b8 i true) (og k (by omega)) rfl rfl (aa a b x 0 c) y
  rw [CW,CW] at h
  have f:=seq h (ih (by omega) (y*(d i).aZ))
  simpa only [sF,og,dG,Ux,i] using f
def ba{N:H}(c:mj N) (a b:H):=pa a+pa b+sF c N le_rfl (b^3)
lemma FN{m N:H}(d:mj N) (a b:H) (c:qZ1 (Z m)):
  (next (aC d m).step)^[ba d a b] (Y (cfg (.hZ false .aA) (aa a b 0 0 c)))=
   Y (cfg .ag (aa a b (a^3) ((b^3)*dG d N le_rfl) c)):=by
 have f:=As (aj d m) (qX m false) (.hZ false) (.hZ true .aA)
  (fun _=>rfl) (aa a b 0 0 c) a
 have e:=As (aj d m) (qX m true) (.hZ true) (og N le_rfl)
  (fun _=>rfl) (aa a b (a^3) 0 c) b
 change (next _)^[pa a] (Y (cfg _ (aq _ _ (af a) (af 0) [] [])))=_ at f
 change (next _)^[pa b] (Y (cfg _ (aq _ _ (af b) (af 0) [] [])))=_ at e
 rw [Aq,Aq] at f
 rw [Ar,Ar] at e
 exact seq (seq f e) (Ek d a b (a^3) c N le_rfl (b^3))
def jJ:mj 21:=fun i=>if i.val<11 then .two else if i.val<20 then .A0 else .Dl
lemma Hg:dG jJ 21 le_rfl=28000000000:=by decide
def Hi{m:H}(a b:H) (c:qZ1 (Z m)):
  Sa (aC jJ m).step
   (cfg (.hZ false .aA) (aa a b 0 0 c))
   (Y (cfg .ag (aa a b (hF.dz a)
    (hF.dy b) c))) (ba jJ a b) where
 steps:=ba jJ a b
 evals_in_steps:=by
  have h:=FN jJ a b c
  rw [Hg,Ue (b^3)] at h
  exact h
 steps_le_m:=le_rfl
def Fa{m:H}(e:ah m ≃ K) (M:L->ay K L) (d:ak 21->L)
  (f:∀ pc,pc≠.ag->M (d pc)=bW.bd e d (aj jJ m pc))
  (a b:H) (c:qZ1 (Z m)):Sa (Sc M)
   (cfg (d (.hZ false .aA)) (aa a b 0 0 c∘e.symm))
   (Y (cfg (d .ag) (aa a b (hF.dz a)
    (hF.dy b) c∘e.symm))) (ba jJ a b):=
 bW.eY e d (aj jJ m) M .ag rfl f _ _ rfl (Hi a b c)
end hJ
end
section
namespace ga
open Computability Turing
open a7 (aQ ay an af aL)
open bf (AddPorts cfg)
open b3 (next)
open f8 (bU aq)
variable{K Λ:Type}[DecidableEq K]
def a5 (p:bU K) (a:qZ1 K) (x d t q:H):=
 aq p a (af x) (af d) (af t) (af q)
def hV (p:bU K):AddPorts K where
 src:=p 0
 dst:=p 1
 tmp:=p 2
 sd:=fun h=>(by decide:(0:Z 4)≠1) (p.injective h)
 ts:=fun h=>(by decide:(2:Z 4)≠0) (p.injective h)
 td:=fun h=>(by decide:(2:Z 4)≠1) (p.injective h)
inductive ak where
 | ao | aF | aJ (o:Ordering) | jI | ky | ag
 deriving DecidableEq,Fintype
def jC:Ordering->ak
 | .lt=>.ag
 | .eq | .gt=>.jI
def fX (p:bU K) (a:ak->Λ):ak->ay K Λ
 | .ao=>.peek (p 1) (fun _ s=>s.isSome) (.branch id (an (a .aF)) (an (a .ag)))
 | .aF=>d3.eT (hV p) (a .aF)
  (fun o=>a (.aJ o))
 | .aJ o=>d3.eW (hV p)
  (a (.aJ o)) (a (jC o))
 | .jI=>.pop (p 1) (fun _ s=>s.isSome) (.branch id
  (.pop (p 0) (fun v _=>v) (.push (p 2) (fun _=>aL) (an (a .jI))))
  (an (a .ky)))
 | .ky=>.pop (p 2) (fun _ s=>s.isSome) (.branch id
  (.push (p 1) (fun _=>aL) (an (a .ky)))
  (.push (p 3) (fun _=>aL) (an (a .aF))))
 | .ag=>.halt
def cI (M:Λ->ay K Λ) (p:bU K) (a:ak->Λ):Prop:=
 ∀ l,l≠.ag->M (a l)=fX p a l
section Caller
variable (M:Λ->ay K Λ) (p:bU K) (ab:ak->Λ)
 (ok:cI M p ab) (base:qZ1 K)
include ok in
lemma Pk (x d q:H):
  (next (Sc M))^[2*d+2] (Y (cfg (ab .jI) (a5 p base (x+d) d 0 q)))=
   Y (cfg (ab .aF) (a5 p base x d 0 (q+1))):=by
 let c:=fun l x d t q=>Y (cfg (ab l) (a5 p base x d t q))
 have e (a b t:H):next (Sc M) (c .jI (a+1) (b+1) t q)=
   c .jI a b (t+1) q:=by
  simp [c,a5,next,cfg,Sc,ok .jI (by decide),fX,Sd,an,
   af,Sg]
 have j (a t:H):next (Sc M) (c .jI a 0 t q)=c .ky a 0 t q:=by
  simp [c,a5,next,cfg,Sc,ok .jI (by decide),fX,Sd,an,af]
 have h (b t:H):next (Sc M) (c .ky x b (t+1) q)=
   c .ky x (b+1) t q:=by
  simp [c,a5,next,cfg,Sc,ok .ky (by decide),fX,Sd,an,
   af,Sg]
 have f (b:H):next (Sc M) (c .ky x b 0 q)=c .aF x b 0 (q+1):=by
  simp [c,a5,next,cfg,Sc,ok .ky (by decide),fX,Sd,an,
   af,Sg]
 have i (b t:H):(next (Sc M))^[b+1] (c .jI (x+b) b t q)=
   c .ky x 0 (b+t) q:=by
  induction b generalizing t with
  | zero=>simpa using j x t
  | succ b ih=>
   rw [show x+(b+1)=(x+b)+1 by omega,Se,e,ih]
   rw [show b+(t+1)=(b+1)+t by omega]
 have g (t b:H):(next (Sc M))^[t+1] (c .ky x b t q)=
   c .aF x (b+t) 0 (q+1):=by
  induction t generalizing b with
  | zero=>simpa using f b
  | succ t ih=>
   rw [Se,h,ih]
   rw [show b+1+t=b+(t+1) by omega]
 change (next (Sc M))^[2*d+2] (c .jI (x+d) d 0 q)=c .aF x d 0 (q+1)
 rw [show 2*d+2=(d+1)+(d+1) by omega,Sf,i]
 simpa using g d 0
include ok in
lemma qS (x d q:H):
  (next (Sc M))^[2*min x d+2] (Y (cfg (ab .aF) (a5 p base x d 0 q)))=
   Y (cfg (ab (jC (compare x d))) (a5 p base x d 0 q)):=by
 exact d3.g2 M (hV p) (ab .aF)
  (fun o=>ab (.aJ o)) (fun o=>ab (jC o)) (ok .aF (by decide))
  (fun o=>ok (.aJ o) (by simp)) _ x d (by simp [a5,hV])
  (by simp [a5,hV]) (by simp [a5,hV,af])
include ok in
lemma kH (d r:H) (c:r<d) (b q:H):
  (next (Sc M))^[b*(4*d+4)+2*r+2]
   (Y (cfg (ab .aF) (a5 p base (r+b*d) d 0 q)))=
   Y (cfg (ab .ag) (a5 p base r d 0 (q+b))):=by
 induction b generalizing q with
 | zero=>
  simpa [UR c.le,Sy,c,jC] using
   qS M p ab ok base r d q
 | succ b ih=>
  let a:=r+b*d
  have f:d<=a+d:=by omega
  have g:jC (compare (a+d) d)=.jI:=by
   simp only [Sy,if_neg (Nat.not_lt.mpr f)]
   split<;>rfl
  have e:=qS M p ab ok base (a+d) d q
  rw [Nat.min_eq_right f,g] at e
  have h:(b+1)*(4*d+4)+2*r+2=
    (b*(4*d+4)+2*r+2)+((2*d+2)+(2*d+2)):=by rw [SF];omega
  rw [show r+(b+1)*d=a+d by dsimp [a];rw [SF];omega,
   h,Sf,Sf (next (Sc M)) (2*d+2) (2*d+2),e,
   Pk M p ab ok base a d q]
  simpa [a,SH,Sk,TC] using ih (q+1)
def c5 (x d:H):=
 if d=0 then 1 else (x/d)*(4*d+4)+2*(x%d)+3
include ok in
lemma AF (x d q:H):
  (next (Sc M))^[c5 x d] (Y (cfg (ab .ao) (a5 p base x d 0 q)))=
   Y (cfg (ab .ag) (a5 p base (x%d) d 0 (q+x/d))):=by
 cases d with
 | zero=>
  simp [c5,next,cfg,Sc,ok .ao (by decide),fX,a5,Sd,an,af]
 | succ d=>
  have a:next (Sc M) (Y (cfg (ab .ao) (a5 p base x (d+1) 0 q)))=
    Y (cfg (ab .aF) (a5 p base x (d+1) 0 q)):=by
   simp [next,cfg,Sc,ok .ao (by decide),fX,a5,Sd,an,
    af,Sg]
  have h:=kH M p ab ok base (d+1) (x%(d+1)) (Nat.mod_lt _ (by omega)) (x/(d+1)) q
  rw [Ue (x/(d+1)) (d+1),Vl] at h
  simp only [c5,Ur,if_false]
  rw [show (x/(d+1))*(4*(d+1)+4)+2*(x%(d+1))+3=
    ((x/(d+1))*(4*(d+1)+4)+2*(x%(d+1))+2)+1 by omega,
   Se,a]
  exact h
lemma h8 (x d:H):c5 x d<=8*x+3:=by
  by_cases a : d = 0
  · simp [c5, a]
  · rw [c5, if_neg a]
    have b := Vl x d
    have c := Vj x d
    rw [show x/d*(4*d+4)+2*(x%d)+3 = 4*(d*(x/d))+4*(x/d)+2*(x%d)+3 by ring]
    omega
end Caller
def uU (p:bU K) (bT:Λ):ay K Λ:=
 .peek (p 1) (fun _ s=>s.isSome) (.branch id
  (.peek (p 0) (fun _ s=>s.isSome) (.branch id
   (.push (p 3) (fun _=>aL) (an bT)) (an bT)))
  (an bT))
def ai (d r:H):H:=if d=0∨r=0 then 0 else 1
lemma Ft (x d:H):(x+d-1)/d=x/d+ai d (x%d):=by
 by_cases a:d=0
 · simp [a,ai]
 have c:0<d:=Sm a
 have e:=Vl x d
 rw [Ue d (x/d)] at e
 have f:=Nat.mod_lt x c
 apply Nat.div_eq_of_lt_le<;>by_cases b:x%d=0<;>
  simp [ai,a,b,Us]<;>omega
lemma N4 (M:Λ->ay K Λ) (p:bU K) (b bT:Λ)
  (c:M b=uU p bT) (a:qZ1 K) (r d q:H):
  next (Sc M) (Y (cfg b (a5 p a r d 0 q)))=
   Y (cfg bT (a5 p a r d 0 (q+ai d r))):=by
 cases d<;>cases r<;>simp [next,cfg,Sc,c,uU,a5,
  Sd,an,af,Sg,ai]
lemma Fs (M:Λ->ay K Λ) (p:bU K) (b:ak->Λ)
  (c:cI M p b) (bT:Λ) (e:M (b .ag)=uU p bT)
  (a:qZ1 K) (x d q:H):
  (next (Sc M))^[c5 x d+1] (Y (cfg (b .ao) (a5 p a x d 0 q)))=
   Y (cfg bT (a5 p a (x%d) d 0 (q+(x+d-1)/d))):=by
 rw [SB,AF M p b c a x d q,
  N4 M p (b .ag) bT e,Ft x d,SH]
end ga
end
section
namespace jx
open Computability Turing
open a7 (aQ ay an af aL)
open bf (AddPorts c1 cJ ig cfg)
open cy (bB)
open b3 (next bI)
open jv (dJ eH ny)
inductive bb where
 | a | b | k | t | num | cV | aU deriving DecidableEq
instance:Fintype bb where
 elems:={.a,.b,.k,.t,.num,.cV,.aU}
 complete x:=by cases x<;>simp
abbrev bU (K:Type):=bb ↪ K
inductive ak where
 | add (di:Bool) | qv (di:Bool)
 | div (di:Bool) (Do:ga.ak) | clear (di:Bool)
 | mul (di:Bool) | gO (di:Bool) | fC (di:Bool) | gP (di:Bool)
 | ag
 deriving DecidableEq,Fintype
def eG (s:Bool):bb:=if s then .t else .k
def tc (s:Bool):ak:=if s then .div false .ao else .add true
def lE (s:Bool):ak:=if s then .div true .ao else .mul true
def eR (s:Bool):ak:=if s then .ag else .mul false
def fq{K:Type}(p:bU K):AddPorts K where
 src:=p .b
 dst:=p .num
 tmp:=p .cV
 sd:=fun h=>(by decide:bb.b≠.num) (p.injective h)
 ts:=fun h=>(by decide:bb.cV≠.b) (p.injective h)
 td:=fun h=>(by decide:bb.cV≠.num) (p.injective h)
def ek{K:Type}(p:bU K):c1 K where
 toAddPorts:=fq p
 ee:=p .k
 aU:=p .aU
 l8:=fun h=>(by decide:bb.k≠.aU) (p.injective h)
 js:=⟨fun h=>(by decide:bb.k≠.b) (p.injective h),
  fun h=>(by decide:bb.k≠.num) (p.injective h),
  fun h=>(by decide:bb.k≠.cV) (p.injective h)⟩
 jm:=⟨fun h=>(by decide:bb.aU≠.b) (p.injective h),
  fun h=>(by decide:bb.aU≠.num) (p.injective h),
  fun h=>(by decide:bb.aU≠.cV) (p.injective h)⟩
private def q4 (s:Bool):Z 4 ↪ bb:=
 ⟨![.num,.a,.cV,eG s],by cases s<;>decide⟩
def jK{K:Type}(p:bU K) (s:Bool):=(q4 s).trans p
variable{K Λ:Type}[DecidableEq K]
def ax (p:bU K) (a:ak->Λ):ak->ay K Λ
 | .add s=>cJ (fq p) (a (.add s)) (a (.qv s))
 | .qv s=>bB (p .cV) (p .b) (a (.qv s)) (a (tc s))
 | .mul s=>ig (ek p) (a (.gO s)) (a (.gP s))
 | .gO s=>cJ (fq p) (a (.gO s)) (a (.fC s))
 | .fC s=>bB (p .cV) (p .b) (a (.fC s)) (a (.mul s))
 | .gP s=>bB (p .aU) (p .k) (a (.gP s)) (a (lE s))
 | .div s .ag=>ga.uU (jK p s) (a (.clear s))
 | .div s l=>ga.fX (jK p s) (fun j=>a (.div s j)) l
 | .clear s=>.pop (p .num) (fun _ x=>x.isSome) (.branch id (an (a (.clear s)))
  (.push (p (eG s)) (fun _=>aL) (an (a (eR s)))))
 | .ag=>.halt
def cI (M:Λ->ay K Λ) (p:bU K) (a:ak->Λ):Prop:=
 ∀ l,l≠.ag->M (a l)=ax p a l
def aa (p:bU K) (c:qZ1 K) (a b k t x:H) (z:K):H0:=
 if z=p .a then af a else if z=p .b then af b else
 if z=p .k then af k else if z=p .t then af t else
 if z=p .num then af x else if z=p .cV∨z=p .aU then [] else c z
lemma qG (p:bU K){f g:qZ1 K}
  (a:∀ s,f (p s)=g (p s)) (b:∀ z,(∀ s,z≠p s)->f z=g z):f=g:=by
  funext z
  by_cases h : ∃ s, z = p s
  · obtain ⟨s,rfl⟩ := h
    exact a s
  · exact b z (fun s he => h ⟨s,he⟩)
private lemma s8 (p:bU K) (c:qZ1 K) (a b k t x:H):
  (fq p).aq (aa p c a b k t 0) (af b) (af x) []=aa p c a b k t x:=by
  apply qG p
  · intro s
    cases s <;> simp [AddPorts.aq, fq, bI, aa, Sb]
  · intro z hz
    simp [AddPorts.aq, fq, bI, aa, Sb, hz]
private lemma uz (p:bU K) (c:qZ1 K) (a b k t x:H):
  (ek p).aq (aa p c a b k t 0) (af b) (af x) [] (af k) []=aa p c a b k t x:=by
  apply qG p
  · intro s
    cases s <;> simp [c1.aq, AddPorts.aq, fq, ek, bI, aa, Sb]
  · intro z hz
    simp [c1.aq, AddPorts.aq, fq, ek, bI, aa, Sb, hz]
def eD (s:Bool) (p:bU K) (c:qZ1 K) (a b q d x:H):=
 if s then aa p c a b d q x else aa p c a b q d x
lemma Hm (s:Bool) (p:bU K) (c:qZ1 K) (a b q d x:H):
  ga.a5 (jK p s) (eD s p c a b 0 d 0) x a 0 q=
   eD s p c a b q d x:=by
  apply qG p
  · intro j
    cases s <;> cases j <;>
   simp [ga.a5,jK,q4,eG,f8.aq,bI,
    eD,aa,af]
  · intro z hz
    cases s <;> simp [ga.a5, jK, q4, eG, f8.aq, bI,
      eD, aa, hz]
lemma Cc (s:Bool) (p:bU K) (c:qZ1 K) (a b q h x y:H):
  Sb (eD s p c a b q h x) (p .num) (af y)=
   eD s p c a b q h y:=by
  apply qG p
  · intro j
    cases s <;> cases j <;> simp [eD, aa, Sb]
  · intro z hz
    cases s <;> simp [eD, aa, Sb, hz]
lemma MZ (s:Bool) (p:bU K) (c:qZ1 K) (a b q h x:H):
  Sb (eD s p c a b q h x) (p (eG s)) (af (q+1))=
   eD s p c a b (q+1) h x:=by
  apply qG p
  · intro j
    cases s <;> cases j <;> simp [eD, aa, eG, Sb]
  · intro z hz
    cases s <;> simp [eD, aa, eG, Sb, hz]
variable (M:Λ->ay K Λ) (p:bU K) (ab:ak->Λ) (ok:cI M p ab)
 (base:qZ1 K)
include ok in
lemma zG (s:Bool) (a b k t x:H):
  (next (Sc M))^[2*b+2] (Y (cfg (ab (.add s)) (aa p base a b k t x)))=
   Y (cfg (ab (tc s)) (aa p base a b k t (x+b))):=by
 simpa only [s8] using bf.ke M (fq p)
  (ab (.add s)) (ab (.qv s)) (ab (tc s)) (ok (.add s) (by simp))
  (ok (.qv s) (by simp)) (aa p base a b k t 0) b x
include ok in
lemma B6 (s:Bool) (a b k t x:H):
  (next (Sc M))^[k*(2*b+4)+2] (Y (cfg (ab (.mul s)) (aa p base a b k t x)))=
   Y (cfg (ab (lE s)) (aa p base a b k t (x+k*b))):=by
 simpa only [uz] using bf.n1 M (ek p)
  (ab (.mul s)) (ab (.gO s)) (ab (.fC s)) (ab (.gP s)) (ab (lE s))
  (ok (.mul s) (by simp)) (ok (.gO s) (by simp)) (ok (.fC s) (by simp))
  (ok (.gP s) (by simp)) (aa p base a b k t 0) b k x
include ok in
private lemma mB (s:Bool) (a b q c x:H):
  (next (Sc M))^[x+1] (Y (cfg (ab (.clear s)) (eD s p base a b q c x)))=
   Y (cfg (ab (eR s)) (eD s p base a b (q+1) c 0)):=by
 have d (v:H):eD s p base a b q c v (p .num)=af v:=by
  cases s<;>simp [eD,aa]
 have e (v:H):eD s p base a b q c v (p (eG s))=af q:=by
  cases s<;>simp [eD,aa,eG]
 induction x with
 | zero=>
  simp only [Si,SO,next,Tn,cfg,Sc,
   ok (.clear s) (by simp),ax,Sd,d,an]
  change Y (⟨Y (ab (eR s)),false,Sb
   (Sb (eD s p base a b q c 0) (p .num) (af 0))
   (p (eG s)) (aL::(Sb (eD s p base a b q c 0)
    (p .num) (af 0) (p (eG s))))⟩:cy.sS K Λ)=_
  rw [Cc,e,show aL::af q=af (q+1) from (Sg).symm,MZ]
 | succ x ih=>
  have h:next (Sc M) (Y (cfg (ab (.clear s)) (eD s p base a b q c (x+1))))=
    Y (cfg (ab (.clear s)) (eD s p base a b q c x)):=by
   simp only [next,Tn,cfg,Sc,ok (.clear s) (by simp),ax,Sd,d,an]
   change Y (cfg (ab (.clear s)) (Sb (eD s p base a b q c (x+1))
    (p .num) (af x)))=_
   rw [Cc]
   rfl
  rw [Se,h,ih]
def m8 (x a:H):=(x%a+1)+(ga.c5 x a+1)
include ok in
lemma CO (s:Bool) (a b c x:H):
  (next (Sc M))^[m8 x a] (Y (cfg (ab (.div s .ao)) (eD s p base a b 0 c x)))=
   Y (cfg (ab (eR s)) (eD s p base a b (ny x a+1) c 0)):=by
 have e:ga.cI M (jK p s) (fun l=>ab (.div s l)):=by
  intro l hl
  cases l<;>first | exact ok (.div s _) (by simp) | contradiction
 have d:=ga.Fs M (jK p s) (fun l=>ab (.div s l)) e (ab (.clear s))
  (ok (.div s .ag) (by simp)) (eD s p base a b 0 c 0) x a 0
 simp only [Hm,Si] at d
 rw [m8,Sf,d]
 exact mB M p ab ok base s a b (ny x a) c (x%a)
def bt (a b:H):=
 let k:=dJ a b
 2*(2*b+2)+m8 (2*b) a+2*(k*(2*b+4)+2)+m8 (2*k*b) a
lemma sO{α:Type}{f:α->α}{i j:H}{u v w:α}
  (first:f^[i] u=v) (a:f^[j] v=w):f^[j+i] u=w:=by
 rw [Sf,first,a]
include ok in
lemma wz (a b:H):
  (next (Sc M))^[bt a b] (Y (cfg (ab (.add false)) (aa p base a b 0 0 0)))=
   Y (cfg (ab .ag) (aa p base a b (dJ a b) (eH a b) 0)):=by
 let k:=dJ a b
 have g:=zG M p ab ok base false a b 0 0 0
 have h:=zG M p ab ok base true a b 0 0 b
 have c:=CO M p ab ok base false a b 0 (2*b)
 have f:=B6 M p ab ok base false a b k 0 0
 have d:=B6 M p ab ok base true a b k 0 (k*b)
 have e:=CO M p ab ok base true a b k (2*k*b)
 simp only [tc,lE,eR,eD,SC,if_false,if_true,
  Si,<-two_mul,<-Ux] at g h f d c e
 have i:bt a b=m8 (2*k*b) a+
   ((k*(2*b+4)+2)+((k*(2*b+4)+2)+(m8 (2*b) a+((2*b+2)+(2*b+2))))):=by
  dsimp only [bt,k]
  ring
 rw [i]
 exact sO (sO (sO (sO (sO g h) c) f) d) e
def bH (a b:H):=
 let k:=dJ a b
 2*(2*b+2)+(9*(2*b)+5)+2*(k*(2*b+4)+2)+(9*(2*k*b)+5)
lemma mb (a b:H):bt a b<=bH a b:=by
 have h (x:H):m8 x a<=9*x+5:=by
  have:=ga.h8 x a
  have:=Nat.mod_le x a
  unfold m8
  omega
 have:=h (2*b)
 have:=h (2*dJ a b*b)
 dsimp only [bt,bH]
 omega
end jx
end
section
namespace fS
open Computability Turing
open a7 (af aQ ay)
open bf (cfg)
open hF (dz dy)
open jv (dJ eH)
abbrev DT:=e6.ah
abbrev ah:=DT⊕Z 6
abbrev zb:=hJ.ak 21
abbrev y8:=jx.ak
abbrev aN:=zb⊕y8
abbrev ak:=e6.ak⊕aN
abbrev iy:y8->ak:=fun l=>.inr (.inr l)
abbrev aH:aN:=.inl (.hZ false .aA)
def iY:zb->ak
 | .ag=>iy (.add false)
 | l=>.inr (.inl l)
def He:hJ.ah 6->ah
 | .inl (.arg false)=>.inl e6.mT
 | .inl (.arg true)=>.inl e6.mH
 | .inl (.result false)=>.inr 0
 | .inl (.result true)=>.inr 1
 | .inl .dG=>.inr 2
 | .inl .tmp=>.inl (Y none)
 | .inr i=>match i.val with
  | 0=>.inl none
  | 1=>.inl e6.k9
  | 2=>.inl e6.iZ
  | 3=>.inr 3
  | 4=>.inr 4
  | _=>.inr 5
def Hf:ah->hJ.ah 6
 | .inl none=>.inr 0
 | .inl (Y none)=>.inl .tmp
 | .inl (Y (Y i))=>match i.val with
  | 0=>.inr 1
  | 1=>.inr 2
  | 2=>.inl (.arg false)
  | _=>.inl (.arg true)
 | .inr i=>match i.val with
  | 0=>.inl (.result false)
  | 1=>.inl (.result true)
  | 2=>.inl .dG
  | 3=>.inr 3
  | 4=>.inr 4
  | _=>.inr 5
def mI:hJ.ah 6 ≃ ah where
 toFun:=He
 invFun:=Hf
 left_inv:=by decide
 right_inv:=by decide
def D1:jx.bb->ah
 | .a=>.inr 0 | .b=>.inr 1 | .k=>.inr 3 | .t=>.inr 4
 | .num=>.inr 2 | .cV=>.inl (Y none) | .aU=>.inr 5
def s6:jx.bU ah:=⟨D1,by decide⟩
def g7:aN->ay ah ak
 | .inl s=>bW.bd mI iY
  (hJ.aj hJ.jJ 6 s)
 | .inr s=>jx.ax s6 iy s
abbrev aj:=qn.qR aH g7
abbrev aC:FinTM2:=qn.qQ aH g7
def aa (c:H0) (n a b x y k t:H):qZ1 ah:=
 Sum.elim (e6.aG .kg c [] n a b).stk
  (fun i=>match i.val with
   | 0=>af x | 1=>af y | 3=>af k | 4=>af t | _=>[])
def aG (d:ak) (c:H0) (n a b x y k t:H):aC.Cfg:=
 cfg d (aa c n a b x y k t)
def r7 (a:H0) (n k t:H) (i:Z 6):H0:=
 match i.val with | 0=>af n | 1=>a | 3=>af k | 4=>af t | _=>[]
lemma Az (c:H0) (n a b x y k t:H):
  hJ.aa a b x y (r7 c n k t)∘mI.symm=
   aa c n a b x y k t:=by
  funext i
  rcases i with i | j
  · rcases i with _ | (_ | j)
    · rfl
    · rfl
    · fin_cases j <;> rfl
  · fin_cases j <;> rfl
lemma zD (c:H0) (n a b x y k t:H):
  jx.aa s6 (aa c n a b x y 0 0) x y k t 0=
   aa c n a b x y k t:=by
  funext i
  rcases i with i | j
  · rcases i with _ | (_ | j)
    · rfl
    · rfl
    · fin_cases j <;> rfl
  · fin_cases j <;> rfl
def Hh (c:H0) (n a b:H):
  Sa aC.step
   (aG (iY (.hZ false .aA)) c n a b 0 0 0 0)
   (Y (aG (iy (.add false)) c n a b (dz a) (dy b) 0 0))
   (hJ.ba hJ.jJ a b):=by
 have d:∀ s,s≠.ag->aj (iY s)=
   bW.bd mI iY
    (hJ.aj hJ.jJ 6 s):=by
  intro s hs
  cases s with
  | hZ b s=>rfl
  | b8 i b=>rfl
  | ag=>exact Ui (hs rfl)
 have h:=hJ.Fa mI aj iY d a b
  (r7 c n 0 0)
 rw [Az,Az] at h
 exact h
lemma D3 (c:H0) (n a b x y:H):
  (b3.next aC.step)^[jx.bt x y]
   (Y (aG (iy (.add false)) c n a b x y 0 0))=
   Y (aG (iy .ag) c n a b x y (dJ x y) (eH x y)):=by
 have d:jx.cI aj s6 iy:=by
  intro l _
  rfl
 have h:=jx.wz aj s6 iy d
  (aa c n a b x y 0 0) x y
 rw [zD,zD] at h
 exact h
lemma Jp (c:H0) (n a b:H):
  dV.fB (qn.aP aH)
   (fun _:Z 6=>[]) (e6.aG .kg c [] n a b)=
   aG (iY (.hZ false .aA)) c n a b 0 0 0 0:=by
 unfold dV.fB aG cfg
 congr 1
 funext k
 rcases k with k | i
 · rfl
 · fin_cases i<;>rfl
def pK (a b:H):=
 hJ.ba hJ.jJ a b+
  jx.bH (dz a) (dy b)
noncomputable def Mr (a b:H){n:H}(d:qZ2 n):
  Sa aC.step
   (initList aC (bX.aE a b d))
   (Y (aG (iy .ag) (bX.aS d) n a b
    (dz a) (dy b)
    (dJ (dz a) (dy b))
    (eH (dz a) (dy b))))
   (8*(bX.aE a b d).length+4*(a+b)+pK a b):=by
 let c:=bX.aS d
 let h₁:Sa aC.step
   (initList aC (bX.aE a b d))
   (Y (aG (iY (.hZ false .aA)) c n a b 0 0 0 0))
   ((oG.nW a b).eval (bX.aE a b d).length):=
  Eq.mp (congrArg (fun HO:aC.Cfg=>Sa aC.step
   (initList aC (bX.aE a b d)) (Y HO)
   ((oG.nW a b).eval (bX.aE a b d).length))
   (Jp c n a b))
   (qn.Jq aH g7 a b d)
 let h₂:=Hh c n a b
 let h₃:Sa aC.step
   (aG (iy (.add false)) c n a b (dz a) (dy b) 0 0)
   (Y (aG (iy .ag) c n a b (dz a) (dy b)
    (dJ (dz a) (dy b))
    (eH (dz a) (dy b))))
   (jx.bH (dz a) (dy b)):=
  ⟨⟨_,D3 c n a b (dz a) (dy b)⟩,
   jx.mb _ _⟩
 have h:=Sp aC.step _ _ _ _ _
  (Sp aC.step _ _ _ _ _ h₁ h₂) h₃
 refine{h with steps_le_m:=h.steps_le_m.trans ?_}
 simp only [oG.nW,Tc,TQ,
  TF,TR,pK]
 omega
end fS
end
section
namespace d1
open Computability Turing
open a7 (aQ ay an af)
open bf (cfg)
open b3 (next)
variable{K L X:Type}[DecidableEq K]
def dA (b:K) (a bT:L):ay K L:=
 .pop b (fun _ s=>s.isSome) (.branch id (an a) (an bT))
def aq (b:K) (a:X->qZ1 K) (n:H) (x:X):qZ1 K:=
 Sb (a x) b (af n)
section Controller
variable (M:L->ay K L) (aX:K) (bE bn bT:L)
 (ax:M bE=dA aX bn bT) (aa:X->qZ1 K)
include ax in
lemma os (x:X):Sc M (cfg bE (aq aX aa 0 x))=
  Y (cfg bT (aq aX aa 0 x)):=by
 simp [cfg,Sc,ax,dA,an,Sd,aq,af]
include ax in
lemma ma (n:H) (x:X):Sc M (cfg bE (aq aX aa (n+1) x))=
  Y (cfg bn (aq aX aa n x)):=by
 simp [cfg,Sc,ax,dA,an,Sd,aq,af,Sg]
end Controller
def b7 (a:H->X->X):H->X->X
 | 0,x=>x
 | n+1,x=>b7 a n (a n x)
section Execution
variable (M:L->ay K L) (aX:K) (bE bn bT:L)
 (ax:M bE=dA aX bn bT) (aa:X->qZ1 K)
 (cO:H->X->X)
end Execution
section Checkpoints
variable (M:L->ay K L) (aX:K) (bE bn bT:L)
 (ax:M bE=dA aX bn bT) (aa:X->qZ1 K)
 (cO:H->X->X) (steps:H->X->H)
 (Qz:∀ i x,(next (Sc M))^[steps i x] (Y (cfg bn (aq aX aa i x)))=
  Y (cfg bE (aq aX aa i (cO i x))))
end Checkpoints
namespace DV
open bf (AddPorts cJ)
open cy (bB)
end DV
end d1
end
section
namespace fQ
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cJ cfg)
open cy (bB)
open bJ (a0 al)
open b3 (next bI)
open d1 (dA b7)
abbrev bU (K:Type):=Z 6 ↪ K
variable{K L:Type}[DecidableEq K]
def aa (p:bU K) (b:qZ1 K) (n u v a:H) (c:H0) (k:K):=
 if k=p 0 then af n else if k=p 1 then af u else if k=p 2 then af v else
 if k=p 3 then [] else if k=p 4 then af a else if k=p 5 then c else b k
def dst (a:Bool):Z 6:=if a then 1 else 2
def bY (p:bU K) (a:Bool):AddPorts K where
 src:=p 0
 dst:=p (dst a)
 tmp:=p 3
 sd:=p.injective.ne (by cases a<;>decide)
 ts:=p.injective.ne (by decide)
 td:=p.injective.ne (by cases a<;>decide)
inductive aN where
 | ao | g9 | cH | fD | kI | dL | fZ | bA | ag deriving DecidableEq
instance:Fintype aN where
 elems:={.ao,.g9,.cH,.fD,.kI,.dL,.fZ,.bA,.ag}
 complete x:=by cases x<;>simp
def ax (p:bU K) (a:aN->L) (b:L):aN->ay K L
 | .ao=>cJ (bY p true) (a .ao) (a .g9)
 | .g9=>bB (p 3) (p 0) (a .g9) (a .cH)
 | .cH=>dA (p 1) (a .fD) (a .ag)
 | .fD=>cJ (bY p false) (a .fD) (a .kI)
 | .kI=>bB (p 3) (p 0) (a .kI) (a .dL)
 | .dL=>dA (p 2) b (a .fZ)
 | .fZ=>.push (p 5) (fun _=>.comma) (an (a .bA))
 | .bA=>bB (p 4) (p 5) (a .bA) (a .cH)
 | .ag=>.halt
def cI (M:L->ay K L) (p:bU K) (a:aN->L) (b:L):=
 ∀ s,s≠.ag->M (a s)=ax p a b s
variable (M:L->ay K L) (p:bU K) (ab:aN->L) (aK:L)
 (ok:cI M p ab aK) (base:qZ1 K)
private lemma sG (n u v a i:H) (b:H0):
  Sb (aa p base n u v a b) (p 1) (af i)=aa p base n i v a b:=by
 funext k
 by_cases c:k=p 1<;>simp [aa,Sb,c]
lemma Dd (n u v a j:H) (b:H0):
  Sb (aa p base n u v a b) (p 2) (af j)=aa p base n u j a b:=by
 funext k
 by_cases c:k=p 2<;>simp [aa,Sb,c]
lemma C8 (n u v a b:H) (c:H0):
  Sb (aa p base n u v a c) (p 4) (af b)=aa p base n u v b c:=by
 funext k
 by_cases d:k=p 4<;>simp [aa,Sb,d]
lemma De (n u v a:H) (w z:H0):
  Sb (aa p base n u v a w) (p 5) z=aa p base n u v a z:=by
 funext k
 by_cases b:k=p 5<;>simp [aa,Sb,b]
lemma frU (n v a i:H) (b:H0):
  (bY p true).aq (aa p base n 0 v a b) (af n) (af i) []=
   aa p base n i v a b:=by
 funext k
 by_cases h₃:k=p 3
 · subst k;simp [AddPorts.aq,bY,dst,bI,aa]
 by_cases h₀:k=p 0<;>by_cases h₁:k=p 1<;>
  simp_all [AddPorts.aq,bY,dst,bI,Sb,aa]
lemma frV (n u a j:H) (b:H0):
  (bY p false).aq (aa p base n u 0 a b) (af n) (af j) []=
   aa p base n u j a b:=by
 funext k
 by_cases h₃:k=p 3
 · subst k;simp [AddPorts.aq,bY,dst,bI,aa]
 by_cases h₀:k=p 0<;>by_cases h₂:k=p 2<;>
  simp_all [AddPorts.aq,bY,dst,bI,Sb,aa]
include ok in
lemma rx (n:H) (w:H0):
  (next (Sc M))^[2*n+2] (Y (cfg (ab .ao) (aa p base n 0 0 0 w)))=
   Y (cfg (ab .cH) (aa p base n n 0 0 w)):=by
 have h:=bf.ke M (bY p true) (ab .ao) (ab .g9)
  (ab .cH) (ok .ao (by decide)) (ok .g9 (by decide)) (aa p base n 0 0 0 w) n 0
 rwa [Si,frU,frU] at h
include ok in
lemma OM (n u:H) (w:H0):
  (next (Sc M))^[2*n+2] (Y (cfg (ab .fD) (aa p base n u 0 0 w)))=
   Y (cfg (ab .dL) (aa p base n u n 0 w)):=by
 have h:=bf.ke M (bY p false) (ab .fD) (ab .kI)
  (ab .dL) (ok .fD (by decide)) (ok .kI (by decide)) (aa p base n u 0 0 w) n 0
 rwa [Si,frV,frV] at h
include ok in
lemma q8 (n u a:H) (w:H0):
  (next (Sc M))^[a+2] (Y (cfg (ab .fZ) (aa p base n u 0 a w)))=
   Y (cfg (ab .cH) (aa p base n u 0 0 (a0 a++w))):=by
 let c:=fun l b z=>Y (cfg (ab l) (aa p base n u 0 b z))
 have h:next (Sc M) (c .fZ a w)=c .bA a (.comma::w):=by
  have d:aa p base n u 0 a w (p 5)=w:=by simp [aa]
  simp [c,next,cfg,Sc,ok .fZ (by decide),ax,Sd,an,d,De]
 have i (b:H) (z:H0):next (Sc M) (c .bA (b+1) z)=
   c .bA b (aL::z):=by
  have j:aa p base n u 0 (b+1) z (p 4)=aL::af b:=by
   simp [aa,af,Sg]
  have d:aa p base n u 0 (b+1) z (p 5)=z:=by simp [aa]
  simp [c,next,cfg,Sc,ok .bA (by decide),ax,bB,
   a7.de,Sd,an,j,C8,De,d]
 have f (z:H0):next (Sc M) (c .bA 0 z)=c .cH 0 z:=by
  have d:aa p base n u 0 0 z (p 4)=[]:=by simp [aa,af]
  have e:Sb (aa p base n u 0 0 z) (p 4) []=aa p base n u 0 0 z:=
   C8 p base n u 0 0 0 z
  simp [c,next,cfg,Sc,ok .bA (by decide),ax,bB,
   a7.de,Sd,an,d,e]
 have g (b:H) (z:H0):(next (Sc M))^[b+1] (c .bA b z)=
   c .cH 0 (af b++z):=by
  induction b generalizing z with
  | zero=>simpa [af] using f z
  | succ b ih=>
   rw [Se,i,ih]
   simp [af,SE,Sh]
 change (next (Sc M))^[a+2] (c .fZ a w)=c .cH 0 (a0 a++w)
 rw [Se,h,g]
 simp [a0,Sh]
private lemma qZ{A X:Type}(f:A->A) (b d:H->X->A) (e:X->A)
  (c:H->H) (g:H->X->X) (h:H)
  (j:∀ x,f (b 0 x)=e x)
  (l:∀ i x,f (b (i+1) x)=d i x)
  (m : ∀ i < h, ∀ x, f^[c i] (d i x) = b i (g i x))
  (a : H) (n : a <= h) (x : X) :
  f^[a+1+((Sx a).map c).sum] (b a x)=
   e (b7 g a x):=by
 induction a generalizing x with
 | zero=>simpa [b7] using j x
 | succ a ih=>
  have k:a+1+1+((Sx (a+1)).map c).sum=
    (a+1+((Sx a).map c).sum)+(c a+1):=by
   simp [Tj];omega
  rw [k,Sf,Se f (c a),l,
   m a (by omega),ih (by omega),b7]
def aZ (n:H) (a:H->H->H) (u:H):=((Sx n).map (a u)).sum
def uj (n:H) (a:H->H->H) (u:H):=n+1+((Sx n).map (a u)).sum
def pS (n:H) (b a:H->H->H) (u:H):=
 (2*n+2)+uj n b u+(aZ n a u+2)
def rZ (n:H) (b a:H->H->H):=
 (2*n+2)+(n+1+((Sx n).map (pS n b a)).sum)
lemma Ie (c:H->H) (n a:H):
  b7 (fun i b=>b+c i) n a=a+((Sx n).map c).sum:=by
 induction n generalizing a with
 | zero=>simp [b7]
 | succ n ih=>simp [b7,ih,Tj];omega
lemma If (a:H->H) (n:H) (w:H0):
  b7 (fun i z=>a0 (a i)++z) n w=al ((Sx n).map a)++w:=by
 induction n generalizing w with
 | zero=>simp [b7]
 | succ n ih=>simp [b7,ih,Tj,Sh]
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
include ok in
lemma Cn (n:H) (f b:H->H->H)
  (k:∀ u<n,∀ v<n,∀ a w,(next (Sc M))^[f u v]
   (Y (cfg aK (aa p base n u v a w)))=
   Y (cfg (ab .dL) (aa p base n u v (a+b u v) w))) (w:H0):
  (next (Sc M))^[rZ n f b] (Y (cfg (ab .ao) (aa p base n 0 0 0 w)))=
   Y (cfg (ab .ag) (aa p base n 0 0 0 (al ((Sx n).map (aZ n b))++w))):=by
 let c:=fun (l:L) u v a z=>Y (cfg l (aa p base n u v a z))
 have j (u:H) (hu:u<n) (z:H0):
   (next (Sc M))^[uj n f u] (c (ab .dL) u n 0 z)=
   c (ab .fZ) u 0 (aZ n b u) z:=by
  have h:=qZ (next (Sc M)) (fun v a=>c (ab .dL) u v a z)
   (fun v a=>c aK u v a z) (fun a=>c (ab .fZ) u 0 a z) (f u)
   (fun v a=>a+b u v) n (fun a=>by
    have e:aa p base n u 0 a z (p 2)=[]:=by simp [aa,af]
    have d:Sb (aa p base n u 0 a z) (p 2) []=aa p base n u 0 a z:=
     Dd p base n u 0 a 0 z
    simp [c,next,cfg,Sc,ok .dL (by decide),ax,dA,Sd,an,
     e,d]) (fun v a=>by
    have e:aa p base n u (v+1) a z (p 2)=aL::af v:=by simp [aa,af,Sg]
    simp [c,next,cfg,Sc,ok .dL (by decide),ax,dA,Sd,an,e,Dd])
   (fun v hv a=>k u hu v hv a z) n le_rfl 0
  simpa only [uj,aZ,Ie,Si] using h
 have i (u:H) (hu:u<n) (z:H0):
   (next (Sc M))^[pS n f b u] (c (ab .fD) u 0 0 z)=
   c (ab .cH) u 0 0 (a0 (aZ n b u)++z):=
  a4 (a4 (OM M p ab aK ok base n u z) (j u hu z))
   (q8 M p ab aK ok base n u _ z)
 have g:=qZ (next (Sc M)) (fun u z=>c (ab .cH) u 0 0 z)
  (fun u z=>c (ab .fD) u 0 0 z) (fun z=>c (ab .ag) 0 0 0 z) (pS n f b)
  (fun u z=>a0 (aZ n b u)++z) n (fun z=>by
   have e:aa p base n 0 0 0 z (p 1)=[]:=by simp [aa,af]
   have d:Sb (aa p base n 0 0 0 z) (p 1) []=aa p base n 0 0 0 z:=
    sG p base n 0 0 0 0 z
   simp [c,next,cfg,Sc,ok .cH (by decide),ax,dA,Sd,an,
    e,d]) (fun u z=>by
   have e:aa p base n (u+1) 0 0 z (p 1)=aL::af u:=by simp [aa,af,Sg]
   simp [c,next,cfg,Sc,ok .cH (by decide),ax,dA,Sd,an,e,sG])
  i n le_rfl w
 rw [If] at g
 exact a4 (rx M p ab aK ok base n w) g
lemma vc (f:H->H) (n b:H) (h:∀ i<n,f i≤b):
  ((Sx n).map f).sum<=n*b:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  simp only [Tj,TO,UU,Vm,List.sum_singleton,SF]
  exact SJ (ih (fun i hi=>h i (by omega))) (h n (by omega))
lemma Cm (n:H) (b a:H->H->H) (T:H)
  (d:∀ u<n,∀ v<n,b u v≤T) (e:∀ u<n,∀ v<n,a u v≤1):
  rZ n b a<=n^2*T+4*n^2+8*n+3:=by
 have c (u:H) (hu:u<n):pS n b a u<=n*T+4*n+5:=by
  have h₁:=vc (b u) n T (d u hu)
  have h₂:=vc (a u) n 1 (e u hu)
  simp only [Vq] at h₂
  unfold pS uj aZ
  omega
 have h:=vc (pS n b a) n (n*T+4*n+5) c
 calc
  rZ n b a<=(2*n+2)+(n+1+n*(n*T+4*n+5)):=
   SU (SU h _) _
  _=n^2*T+4*n^2+8*n+3:=by ring
end fQ
end
section
namespace b5
open Computability Turing
open a7 (af aQ ay an)
open bf (AddPorts c1 cJ ig cfg)
open cy (bB)
open b3 (next)
inductive bb where
 | cD | bm | cV | aO | aD | row | cz | kG deriving DecidableEq
instance:Fintype bb where
 elems:={.cD,.bm,.cV,.aO,.aD,.row,.cz,.kG}
 complete x:=by cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
inductive ak where
 | aA | c4 | ie | gO | fC | gP
 | dR | aJ | eN | ag deriving DecidableEq
instance:Fintype ak where
 elems:={.aA,.c4,.ie,.gO,.fC,.gP,.dR,.aJ,.eN,.ag}
 complete x:=by cases x<;>simp
def bY (m:H):AddPorts (ah m) where
 src:=.inl .cz
 dst:=.inl .cD
 tmp:=.inl .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def ek (m:H):c1 (ah m) where
 src:=.inl .aD
 ee:=.inl .row
 dst:=.inl .cD
 tmp:=.inl .cV
 aU:=.inl .kG
 sd:=by simp
 ts:=by simp
 td:=by simp
 l8:=by simp
 js:=by simp
 jm:=by simp
def CH:Z 4->bb:=![.cD,.bm,.cV,.aO]
def gS (m:H):f8.bU (ah m) where
 toFun i:=.inl (CH i)
 inj':=fun i j h=>by
  have a:TL CH:=by decide
  exact a (Sum.inl.inj h)
def bR{K b:Type}(a:K) (c d:b):ay K b:=
 .pop a (fun _ s=>s.isSome) (.branch id (an c) (an d))
def aj (m:H):ak->ay (ah m) ak
 | .aA=>cJ (bY m) .aA .c4
 | .c4=>bB (bY m).tmp (bY m).src .c4 .ie
 | .ie=>ig (ek m) .gO .gP
 | .gO=>cJ (ek m).toAddPorts .gO .fC
 | .fC=>bB (ek m).tmp (ek m).src .fC .ie
 | .gP=>bB (ek m).aU (ek m).ee .gP .dR
 | .dR=>f8.dB (gS m) .dR .aJ
 | .aJ=>f8.de (gS m) .aJ .eN
 | .eN=>bR (.inl .cD) .eN .ag
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inl .aO
 Γ _:=aQ
 Λ:=ak
 main:=.aA
 σ:=Bool
 initialState:=false
 m:=aj m
def aa{m:H}(n u v a:H) (c b:H0) (d:qZ1 (Z m)):
  qZ1 (ah m)
 | .inl .cD=>af a
 | .inl .bm=>c
 | .inl .cV | .inl .kG=>[]
 | .inl .aO=>b
 | .inl .aD=>af n
 | .inl .row=>af u
 | .inl .cz=>af v
 | .inr i=>d i
def aG{m:H}(l:ak) (n u v a:H) (b c:H0) (d:qZ1 (Z m)):
 (aC m).Cfg:=cfg l (aa n u v a b c d)
variable{m:H}
lemma Ah (n u v a:H) (c b:H0) (d:qZ1 (Z m)):
  (bY m).aq (aa n u v 0 c b d) (af v) (af a) []=
   aa n u v a c b d:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
private lemma uz (n u v a:H) (c b:H0) (d:qZ1 (Z m)):
  (ek m).aq (aa n u v 0 c b d) (af n) (af a) [] (af u) []=
   aa n u v a c b d:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
private lemma sf (n u v a:H) (c b:H0) (d:qZ1 (Z m)):
  f8.aq (gS m) (aa n u v 0 [] [] d) (af a) c [] b=
   aa n u v a c b d:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma Gx (n u v:H) (b a:H0) (c:qZ1 (Z m)):
  (next (aC m).step)^[2*v+2] (Y (aG .aA n u v 0 b a c))=
   Y (aG .ie n u v v b a c):=by
 have h:=bf.ke (aj m) (bY m) .aA .c4 .ie
  rfl rfl (aa n u v 0 b a c) v 0
 rw [Si,Ah,Ah] at h
 exact h
lemma cD (n u v:H) (b a:H0) (c:qZ1 (Z m)):
  (next (aC m).step)^[u*(2*n+4)+2] (Y (aG .ie n u v v b a c))=
   Y (aG .dR n u v (u*n+v) b a c):=by
 have h:=bf.n1 (aj m) (ek m) .ie .gO .fC
  .gP .dR rfl rfl rfl rfl (aa n u v 0 b a c) n u v
 rw [uz,uz,Sk v (u*n)] at h
 exact h
lemma Nm{n:H}(a:qZ2 n) (u v:Z n)
  (b:H0) (c:qZ1 (Z m)):
  (next (aC m).step)^[2*(u.val*n+v.val)+2]
   (Y (aG .dR n u v (u.val*n+v.val) (bX.aS a) b c))=
   Y (aG .eN n u v (u.val*n+v.val) (bX.aS a)
    (.bit (a u v)::b) c):=by
 have h:=f8.Lu (aj m) (gS m)
  .dR .aJ .eN rfl rfl (aa n u v 0 [] [] c) a u v b
 rw [sf,sf] at h
 exact h
lemma Kn{n:H}(a:qZ2 n) (u v:Z n)
  (b:H0) (c:qZ1 (Z m)):
  (next (aC m).step)^[4*(u.val*n+v.val)+4*u.val+6]
   (Y (aG .aA n u v 0 (bX.aS a) b c))=
   Y (aG .eN n u v (u.val*n+v.val) (bX.aS a)
    (.bit (a u v)::b) c):=by
 have d:4*(u.val*n+v.val)+4*u.val+6=
   (2*(u.val*n+v.val)+2)+((u.val*(2*n+4)+2)+(2*v.val+2)):=by ring
 rw [d,Sf,Sf _ (u.val*(2*n+4)+2) (2*v.val+2),
  Gx,cD,Nm]
lemma z7 (n u v a w:H) (b c:H0) (d:qZ1 (Z m)):
  Sb (aa n u v a b c d) (.inl .cD) (af w)=
   aa n u v w b c d:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
private lemma wK (n u v a:H) (b c:H0) (d:qZ1 (Z m)):
  (next (aC m).step)^[a+1] (Y (aG .eN n u v a b c d))=
   Y (aG .ag n u v 0 b c d):=by
 have e (a:H):(aC m).step (aG .eN n u v (a+1) b c d)=
   Y (aG .eN n u v a b c d):=by
  change Y (Sd (bR (.inl .cD:ah m) ak.eN .ag)
   false (aa n u v (a+1) b c d))=_
  simp only [bR,Sd,an]
  change Y (⟨Y ak.eN,false,Sb (aa n u v (a+1) b c d)
   (.inl .cD) (af a)⟩:(aC m).Cfg)=_
  exact congrArg (fun s=>Y (cfg ak.eN s)) (z7 n u v (a+1) a b c d)
 induction a with
 | zero=>
  change (aC m).step (aG .eN n u v 0 b c d)=_
  change Y (⟨Y ak.ag,false,Sb (aa n u v 0 b c d)
   (.inl .cD) (af 0)⟩:(aC m).Cfg)=_
  exact congrArg (fun s=>Y (cfg ak.ag s)) (z7 n u v 0 0 b c d)
 | succ a ih=>
  rw [Se]
  change (next (aC m).step)^[a+1] ((aC m).step (aG .eN n u v (a+1) b c d))=_
  rw [e,ih]
lemma FR{n:H}(a:qZ2 n) (u v:Z n)
  (b:H0) (c:qZ1 (Z m)):
  (next (aC m).step)^[5*(u.val*n+v.val)+4*u.val+7]
   (Y (aG .aA n u v 0 (bX.aS a) b c))=
   Y (aG .ag n u v 0 (bX.aS a) (.bit (a u v)::b) c):=by
 have d:5*(u.val*n+v.val)+4*u.val+7=
   (u.val*n+v.val+1)+(4*(u.val*n+v.val)+4*u.val+6):=by omega
 rw [d,Sf,Kn,wK]
def kU{n:H}(a:qZ2 n) (u v:Z n)
  (b:H0) (c:qZ1 (Z m)):
  Sa (aC m).step
   (aG .aA n u v 0 (bX.aS a) b c)
   (Y (aG .ag n u v 0 (bX.aS a) (.bit (a u v)::b) c))
   (5*n^2+4*n):=by
 refine⟨⟨_,FR a u v b c⟩,?_⟩
 change 5*(u.val*n+v.val)+4*u.val+7<=5*n^2+4*n
 have d:u.val*n+v.val+1<=n*n:=calc
  u.val*n+v.val+1<=u.val*n+n:=by omega
  _=(u.val+1)*n:=(SF _ _).symm
  _<=n*n:=So n u.isLt
 rw [pow_two]
 omega
end b5
end
section
namespace dI
open Computability
open ch
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev a3 (n:H):=qZ3 n
lemma uv{α:Type*}(n:H) (f:H->α):
  (Sx n).map f=St (fun v:Z n=>f v.val):=by
 apply Tm (by simp)
 simp
private def count (n:H) (p:H->Bool):H:=
 ((Sx n).map (fun u=>if p u then 1 else 0)).sum
lemma Al (n:H) (p:H->Bool):
  count n p=(Finset.univ.filter (fun u:Z n=>p u.val=true)).card:=by
 rw [count,uv,UZ]
 exact Tl _ _
def lu (n:H) (a:H->H):qZ5:=
 (Sx n).map (fun v=>count n (fun u=>
  decide (a u<a v∨(a u=a v∧u<v))))
lemma DG (n:H) (a:H->H):
  lu n a=aB (bV.lj (fun i:Z n=>a i.val)):=by
 rw [lu,uv,aB]
 apply congrArg St
 funext v
 rw [Al,OMA.oz.n9]
 apply congrArg Finset.card
 ext u
 simp only [SY,SA,true_and,decide_eq_true_eq]
 let w:=fun i:Z n=>a i.val
 let e:=((bV.nU w).orderIsoOfFin (bV.tw w)).symm
 change _↔e (bV.nT w u)<e (bV.nT w v)
 rw [e.lt_iff_lt]
 exact (Uy (x:=(w u,u)) (y:=(w v,v))).symm
def e9 (n:H) (b:List Γ'):qZ5:=
 let a:=(Sx n).map (fun v=>count n (fun u=>gI n b u v))
 lu n (bS a)
lemma zW (n:H) (a:List Γ'):
  e9 n a=aB (bV.lj
   (bV.nQ (fun i j:Z n=>gI n a i j))):=by
 simp only [e9,DG,uv]
 congr 2
 funext v
 simp [bS,v.isLt,Al,bV.nQ]
def BE (b a:H):=if a<b then a else a+1
def fE (a b c:H):H:=
 if c=a then b else BE b (if c<a then c else c-1)
def er (a:qZ5) (u k:H):qZ5:=
 a.map (fE (bS a u) k)
lemma OT{n:H}(a c:Z (n+1)) (j:Z n):
  fE a.val c.val (a.succAbove j).val=(c.succAbove j).val:=by
  have b (p : Z (n+1)) : (p.succAbove j).val = if j.val < p.val then j.val else j.val+1 := by
    by_cases h : j.val < p.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < p from h), if_pos h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (show p <= j.castSucc from Uq h), if_neg h]
      rfl
  rw [b, b]
  unfold fE BE
  split_ifs <;> omega
lemma ym{n:H}(a:a3 n) (u k:Z n):
  er (aB a) u.val k.val=aB (bV.er a u k):=by
 rw [er,se]
 unfold aB
 rw [Uk]
 apply congrArg St
 funext x
 cases n with
 | zero=>exact u.elim0
 | succ n=>
    change fE (a u).val k.val (a x).val = ((finSuccEquiv' k).symm ((finSuccEquiv' (a u)) (a x))).val
    by_cases b : a x = a u
    · simp [b, fE]
    · obtain ⟨j, hj⟩ := Tz b
      rw [<- hj, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
      exact OT _ _ _
def fW (n:H) (a:qZ5):List (qZ5):=
 ((Sx n)×ˢ (Sx n)).map (fun p=>er a p.1 p.2)
lemma Lr{A B C D E:Type*}(a:List A) (b:List B)
  (f:A->C) (g:B->D) (h:C×D->E):
  ((a.map f)×ˢ (b.map g)).map h=(a×ˢ b).map (fun p=>h (f p.1,g p.2)):=by
 induction a with
 | nil=>simp
 | cons x a ih=>simp [List.product_cons,Td,SI,ih]
lemma Fm{n:H}(a:a3 n):
  fW n (aB a)=(bV.fW a).map aB:=by
 have b:Sx n=(Sr n).map Uz:=by
  apply Tm (by simp)
  simp
 rw [fW,b,Lr]
 simp [bV.fW,Td,SI,ym]
lemma K3 (n:H) (a:List Γ') (b:a3 n):
  ja n a (aB b)=cost (fun i j:Z n=>gI n a i j) b:=by
 unfold ja cost
 simp only [uv,UZ,se]
 rw [Finset.card_eq_sum_ones]
 rw [<-Fintype.sum_prod_type']
 simp
def gN (n:H) (b:List Γ') (a:qZ5):Option (qZ5):=
 let c:=ja n b a
 (fW n a).find? fun b2=>decide (ja n b b2<c)
lemma BB (n:H) (a:List Γ') (b:a3 n):
  gN n a (aB b)=
   (bV.gN (cost (fun i j:Z n=>gI n a i j)) b).map aB:=by
 simp [gN,bV.gN,Fm,List.find?_map,K3]
def dX (n:H) (a:List Γ'):H->qZ5->qZ5
 | 0,aI=>aI
 | aX+1,aI=>match gN n a aI with
  | none=>aI
  | some better=>dX n a aX better
lemma C6 (n:H) (c:List Γ') (a:H) (b:a3 n):
  dX n c a (aB b)=
   aB (bV.dX (cost (fun i j:Z n=>gI n c i j)) a b):=by
 induction a generalizing b with
 | zero=>rfl
 | succ a ih=>
  simp only [dX,bV.dX,BB]
  cases bV.gN (cost (fun i j:Z n=>gI n c i j)) b with
  | none=>rfl
  | some σ=>exact ih σ
def gq (n:H) (a:List Γ'):qZ5:=dX n a (n*n) (e9 n a)
lemma Eg (n:H) (a:List Γ'):
  gq n a=bV.iB ⟨n,fun i j=>gI n a i j⟩:=by
 rw [gq,zW,C6]
 rfl
lemma Eh{n:H}(a:qZ2 n):
  gq n (fM a)=bV.iB ⟨n,a⟩:=by
 rw [Eg]
 have b:(fun i j:Z n=>gI n (fM a) i j)=a:=
  funext fun i=>funext fun j=>nt a i j
 rw [b]
end dI
end
section
namespace dv
open Computability Turing
open a7 (aQ ay af aL an)
open bf (cfg)
open bJ (al)
open bX (aS)
open b3 (next)
open b5 (bb)
open fQ (aN)
abbrev ah (m:H):=b5.ah (m+2)
abbrev vF:=b5.ak
def ix (m:H):Z 2 ↪ Z (m+2):=Vd (by omega)
private def yJ:Z 6 ↪ (bb⊕Z 2):=
 ⟨![.inl .aD,.inl .cz,.inl .row,.inl .cV,.inr 0,.inr 1],by decide⟩
def aM (m:H):fQ.bU (ah m):=
 yJ.trans ((SZ bb).sumMap (ix m))
inductive ak where
 | bG (s:aN) | mo (s:vF) | wU
 deriving DecidableEq,Fintype
def s9:vF->ak
 | .ag=>.wU
 | s=>.mo s
def aj (m:H):ak->ay (ah m) ak
 | .bG s=>fQ.ax (aM m) ak.bG (.mo .aA) s
 | .mo s=>bW.bd (Sq _) s9 (b5.aj (m+2) s)
 | .wU=>.pop (.inl .aO) (fun _ s=>decide (s=Y (.bit true))) (.branch id
  (.push (.inr (ix m 0)) (fun _=>aL) (an (.bG .dL))) (an (.bG .dL)))
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inr (ix m 1)
 Γ _:=aQ
 Λ:=ak
 main:=.bG .ao
 σ:=Bool
 initialState:=false
 m:=aj m
def f1{m:H}(a:H) (w:H0) (b:Z (m+2)->H0) (i:Z (m+2)):=
 if i=ix m 0 then af a else if i=ix m 1 then w else b i
def aa{m n:H}(c:qZ2 n) (d:H0)
  (b:Z (m+2)->H0) (u v a:H) (w:H0):=
 b5.aa n v u 0 (aS c) d (f1 a w b)
variable{m n:H}(adj:qZ2 n) (out:H0) (base:Z (m+2)->H0)
private lemma ku (u v a:H) (w:H0):
  fQ.aa (aM m) (aa adj out base 0 0 0 []) n u v a w=
   aa adj out base u v a w:=by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · change (if Tg i = (Tg (ix m 0) : ah m) then af a else
      if Tg i = (Tg (ix m 1) : ah m) then w else f1 0 [] base i) = f1 a w base i
    by_cases h₀ : i = ix m 0 <;> by_cases h₁ : i = ix m 1 <;> simp_all [f1]
def h6 (u v:H):H:=if ch.gI n (aS adj) v u then 1 else 0
def bt (n u v:H):=5*(v*n+u)+4*v+8
def dK:=(Sx n).map (fQ.aZ n (h6 adj))
def c5:=fQ.rZ n (bt n) (h6 adj)
private lemma w4 (u v : Z n) (a : H) (w : H0) :
    (next (Sc (aj m)))^[bt n u v] (Y (cfg (.mo .aA) (aa adj out base u v a w))) =
      Y (cfg (.bG .dL) (aa adj out base u v (a+h6 adj u v) w)) := by
  let d := f1 a w base
  have j (s : vF) (h : s ≠ .ag) : aj m (s9 s) =
      bW.bd (Sq _) s9 (b5.aj (m+2) s) := by
    cases s <;> first | rfl | contradiction
  let h := bW.eY (Sq (ah m)) s9
    (b5.aj (m+2)) (aj m) .ag rfl j
    (b5.aG .aA n v u 0 (aS adj) out d)
    (b5.aG .ag n v u 0 (aS adj) (.bit (adj v u)::out) d)
    rfl (b5.kU adj v u out d)
  have first : (next (Sc (aj m)))^[5*(v.val*n+u.val)+4*v.val+7]
      (Y (cfg (.mo .aA) (aa adj out base u v a w))) =
      Y (cfg .wU (aa adj (.bit (adj v u)::out) base u v a w)) := h.evals_in_steps
  have e (b : Bool) :
      Sb (aa adj (.bit b :: out) base u v a w) (.inl .aO) out = aa adj out base u v a w := by
    funext k
    rcases k with s | i
    · cases s <;> rfl
    · rfl
  have c : Sb (aa adj out base u v a w) (.inr (ix m 0)) (aL :: af a) =
      aa adj out base u v (a+1) w := by
    funext k
    rcases k with s | i
    · cases s <;> rfl
    · by_cases g : i = ix m 0
      · subst i; simp [aa, b5.aa, f1, af, Sg]
      · rw [Ss (by simpa using g)]
        simp [aa, b5.aa, f1, g]
  have f (b : Bool) : aa adj (.bit b :: out) base u v a w (.inl .aO) = .bit b :: out := rfl
  have acc (ct : H0) : aa adj ct base u v a w (.inr (ix m 0)) = af a := by
    simp [aa, b5.aa, f1]
  rw [show bt n u v=(5*(v.val*n+u.val)+4*v.val+7)+1 by rfl, SB, first]
  have l : ch.gI n (aS adj) v u = adj v u :=
    ch.nt adj v u
  cases hb : adj v u <;>
    simp [h6, l, hb, next, cfg, Sc, aj, Sd, an, f, e, c, acc]
lemma G8 (w:H0):
  (next (aC m).step)^[c5 adj] (Y (cfg (.bG .ao) (aa adj out base 0 0 0 w)))=
   Y (cfg (.bG .ag) (aa adj out base 0 0 0 (al (dK adj)++w))):=by
 let base':=aa adj out base 0 0 0 []
 have h:=fQ.Cn (aj m) (aM m) ak.bG (.mo .aA)
  (fun _ _=>rfl) base' n (bt n) (h6 adj) (fun u hu v hv a z=>by
   simpa only [base',ku] using w4 adj out base ⟨u,hu⟩ ⟨v,hv⟩ a z) w
 change (next (Sc (aj m)))^[c5 adj] (Y (cfg (.bG .ao) (aa adj out base 0 0 0 w)))=
  Y (cfg (.bG .ag) (aa adj out base 0 0 0 (al (dK adj)++w)))
 simpa only [base',ku,c5,dK] using h
def bF (n:H):=5*n^4+4*n^3+5*n^2+8*n+3
lemma h8:c5 adj<=bF n:=by
 have h (u:H) (hu:u<n) (v:H) (hv:v<n):bt n u v<=5*n^2+4*n+1:=by
  have z:=(b5.kU adj ⟨v,hv⟩ ⟨u,hu⟩ [] (fun _:Z 0=>[])).steps_le_m
  change 5*(v*n+u)+4*v+7<=5*n^2+4*n at z
  unfold bt;omega
 have a:=fQ.Cm n (bt n) (h6 adj) (5*n^2+4*n+1) h (by
  intro u hu v hv;unfold h6;split<;>decide)
 calc
  c5 adj<=n^2*(5*n^2+4*n+1)+4*n^2+8*n+3:=a
  _=bF n:=by unfold bF;ring
def G9 (w:H0):
  Sa (aC m).step (cfg (.bG .ao) (aa adj out base 0 0 0 w))
   (Y (cfg (.bG .ag) (aa adj out base 0 0 0 (al (dK adj)++w)))) (bF n):=
 ⟨⟨_,G8 adj out base w⟩,h8 adj⟩
def E9{K L:Type}[DecidableEq K]
  (p:ah m ≃ K) (M:L->ay K L) (l:ak->L)
  (a:∀ pc,pc≠.bG .ag->M (l pc)=bW.bd p l (aj m pc))
  (w:H0):
  Sa (Sc M) (cfg (l (.bG .ao)) ((aa adj out base 0 0 0 w)∘p.symm))
   (Y (cfg (l (.bG .ag)) ((aa adj out base 0 0 0 (al (dK adj)++w))∘p.symm))) (bF n):=
 bW.eY p l (aj m) M (.bG .ag) rfl a _ _ rfl
  (G9 adj out base w)
@[simp] lemma tP:(dK adj).length=n:=by simp [dK]
lemma vo (u:H):fQ.aZ n (h6 adj) u<=n:=by
 simpa only [fQ.aZ,Vq] using fQ.vc (h6 adj u) n 1
  (by intro i hi;unfold h6;split<;>decide)
lemma jZ:(al (dK adj)).length<=n*(n+1):=by
 have h:=b0.jZ (dK adj) (n+1) (by
  intro v hv
  obtain⟨u,_,rfl⟩:=List.mem_map.mp hv
  exact Nat.lt_succ_of_le (vo adj u))
 simpa only [tP] using h
lemma EK:dI.e9 n (aS adj)=
 dI.lu n (ch.bS (dK adj)):=rfl
end dv
end
section
namespace iP
open Turing Computability
open a7 (ay aQ af)
open f8 (cfg aq)
open bJ (al)
open b3 (next)
abbrev bU (K:Type):=Z 6 ↪ K
def xc:Z 4 ↪ Z 6:=⟨![0,2,3,4],by decide⟩
def yD:Z 4 ↪ Z 6:=⟨![1,2,3,5],by decide⟩
def wN{K:Type}(p:bU K):bf.AddPorts K where
 src:=p 4
 dst:=p 5
 tmp:=p 3
 sd:=p.injective.ne (by decide)
 ts:=p.injective.ne (by decide)
 td:=p.injective.ne (by decide)
inductive aN where
 | iF | kR | m6 | qD | cmp | aJ (o:Ordering) | oX (o:Ordering) | oY (o:Ordering)
 deriving DecidableEq,Fintype
def ax{K b:Type}(p:bU K) (a:aN->b) (c:Ordering->b):aN->ay K b
 | .iF=>bJ.lr (xc.trans p) (a .iF) (a .kR)
 | .kR=>bJ.de (xc.trans p) (a .kR) (a .m6)
 | .m6=>bJ.lr (yD.trans p) (a .m6) (a .qD)
 | .qD=>bJ.de (yD.trans p) (a .qD) (a .cmp)
 | .cmp=>d3.eT (wN p) (a .cmp) (fun o=>a (.aJ o))
 | .aJ o=>d3.eW (wN p) (a (.aJ o)) (a (.oX o))
 | .oX o=>a9.bR (p 4) (a (.oX o)) (a (.oY o))
 | .oY o=>a9.bR (p 5) (a (.oY o)) (c o)
def jj (a:qZ5) (i:Z a.length):=2*((al (a.take i.val)).length+a.get i)+2
def ba (a:qZ5) (i j:Z a.length):=
 jj a i+jj a j+(2*min (a.get i) (a.get j)+2)+(a.get i+1)+(a.get j+1)
variable{K Λ:Type}[DecidableEq K]
private lemma sf (M:Λ->ay K Λ) (p:f8.bU K)
  (c d bT:Λ) (n:M c=bJ.lr p c d)
  (f:M d=bJ.de p d bT)
  (b:qZ1 K) (a:qZ5) (i:Z a.length) (m:b (p 0)=af i.val)
  (o:b (p 1)=al a) (l:b (p 2)=[]) (g:b (p 3)=[]):
  (next (Sc M))^[jj a i] (Y (cfg c b))=
   Y (cfg bT (Sb b (p 3) (af (a.get i)))):=by
 have e:aq p b (af i.val) (al a) [] []=b:=by
  funext k
  by_cases h₀:k=p 0
  · subst k;simp [m]
  by_cases h₁:k=p 1
  · subst k;simp [o]
  by_cases h₂:k=p 2
  · subst k;simp [l]
  by_cases h₃:k=p 3
  · subst k;simp [g]
  apply f8.lN
  intro s;fin_cases s<;>assumption
 have j:aq p b (af i.val) (al a) [] (af (a.get i))=
   Sb b (p 3) (af (a.get i)):=by
  conv_rhs=>rw [<-e]
  simp
 have h:=bJ.sg M p c d bT n f b a i.val i.isLt 0
 change (next (Sc M))^[jj a i] (Y (cfg c (aq p b (af i.val) (al a) [] [])))=
   Y (cfg bT (aq p b (af i.val) (al a) [] (af (0+a.get i)))) at h
 simpa only [Si,e,j] using h
private lemma a4{X:Type*}{f:X->X}{x y z:X}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk,Sf,d,c]
lemma CA (M:Λ->ay K Λ) (p:bU K) (d:aN->Λ) (k:Ordering->Λ)
  (g:∀ s,M (d s)=ax p d k s) (e:qZ1 K)
  (f:qZ5) (i j:Z f.length) (O:e (p 0)=af i.val) (F:e (p 1)=af j.val)
  (D:e (p 2)=al f) (z:e (p 3)=[]) (C:e (p 4)=[]) (E:e (p 5)=[]):
  (next (Sc M))^[ba f i j] (Y (cfg (d .iF) e))=
   Y (cfg (k (compare (f.get i) (f.get j))) e):=by
 let a:=f.get i
 let b:=f.get j
 let o:=compare a b
 let m:=Sb e (p 4) (af a)
 let c:=Sb m (p 5) (af b)
 let l:=Sb e (p 5) (af b)
 have u{v w:Z 6}(h:v≠w):p v≠p w:=p.injective.ne h
 have n (v:Z 6) (h:v≠4):m (p v)=e (p v):=Ss (u h) ..
 have A (v:Z 6) (h:v≠5):c (p v)=m (p v):=Ss (u h) ..
 have H:=sf M (xc.trans p) (d .iF) (d .kR) (d .m6)
  (g .iF) (g .kR) e f i O D z C
 have I:=sf M (yD.trans p) (d .m6) (d .qD) (d .cmp)
  (g .m6) (g .qD) m f j ((n 1 (by decide)).trans F) ((n 2 (by decide)).trans D)
  ((n 3 (by decide)).trans z) ((n 5 (by decide)).trans E)
 have B:c (p 4)=af a:=(A 4 (by decide)).trans (Un ..)
 have J:c (p 5)=af b:=Un ..
 have L:c (p 3)=[]:=(A 3 (by decide)).trans ((n 3 (by decide)).trans z)
 have q:=d3.g2 M (wN p) (d .cmp)
  (fun r=>d (.aJ r)) (fun r=>d (.oX r)) (g .cmp) (fun r=>g (.aJ r))
  c a b B J L
 have y:=a9.da M (p 4) (d (.oX o)) (d (.oY o)) (g (.oX o)) c
 have t:=a9.da M (p 5) (d (.oY o)) (k o) (g (.oY o)) l
 have G:Sb c (p 4) []=l:=by
  unfold c m l
  rw [Function.update_comm (u (by decide:(5:Z 6)≠4)),UQ,<-C,SP]
 have N:Sb l (p 5) []=e:=by
  dsimp only [l]
  rw [UQ,<-E,SP]
 have x:l (p 5)=af b:=Un ..
 rw [B,G] at y
 rw [x,N] at t
 simp only [af,Sn] at y t
 exact a4 (a4 (a4 (a4 H I) q) y) t
lemma CE (a:qZ5) (i:Z a.length):
  jj a i<=2*(al a).length∧a.get i+1<=(al a).length:=by
 have h:a.take i.val++a.get i::a.drop (i.val+1)=a:=by
  change a.take i.val++a[i.val]::a.drop (i.val+1)=a
  rw [<-Tb i.isLt,TK]
 have b:=congrArg (fun l=>(al l).length) h
 simp only [bJ.oa,bJ.jk,
  Su,bJ.k5] at b
 unfold jj
 omega
lemma d4 (a:qZ5) (i j:Z a.length):ba a i j<=8*(al a).length:=by
 obtain⟨hi,ha⟩:=CE a i
 obtain⟨hj,hb⟩:=CE a j
 unfold ba
 omega
end iP
end
section
namespace c3
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cfg)
open bJ (al)
open ch (bS gI)
open b3 (next)
abbrev ah (m:H):=b5.ah (m+5)
abbrev bb:=b5.bb
abbrev DU:=fQ.aN
abbrev DY:=iP.aN
def ix (m:H):Z 5 ↪ Z (m+5):=Vd (by omega)
def K5:Z 6 ↪ (bb⊕Z 5):=
 ⟨![.inl .aD,.inl .cz,.inl .row,.inl .cV,.inr 0,.inr 2],by decide⟩
def La:Z 6 ↪ (bb⊕Z 5):=
 ⟨![.inl .row,.inl .cz,.inr 1,.inl .cV,.inr 3,.inr 4],by decide⟩
def qW (m:H):=K5.trans ((SZ bb).sumMap (ix m))
def gS (m:H):=La.trans ((SZ bb).sumMap (ix m))
def xM (m:H):AddPorts (ah m):=
 ⟨.inl .row,.inl .cz,.inl .cV,by simp,by simp,by simp⟩
inductive ak where
 | bG (s:DU) | a6 (s:DY) | ids | uR (o:Ordering) | eE (o:Ordering)
 deriving DecidableEq,Fintype
def nq (o:Ordering):=if o=.eq then ak.ids else .eE o
def aj (m:H):ak->ay (ah m) ak
 | .bG s=>fQ.ax (qW m) ak.bG (.a6 .iF) s
 | .a6 s=>iP.ax (gS m) ak.a6 nq s
 | .ids=>d3.eT (xM m) .ids .uR
 | .uR o=>d3.eW (xM m) (.uR o) (.eE o)
 | .eE .lt=>.push (.inr (ix m 0)) (fun _=>aL) (an (.bG .dL))
 | .eE .eq | .eE .gt=>an (.bG .dL)
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inr (ix m 1)
 k₁:=.inr (ix m 2)
 Γ _:=aQ
 Λ:=ak
 main:=.bG .ao
 σ:=Bool
 initialState:=false
 m:=aj m
def uM{m:H}(b:qZ5) (a:qZ1 (ah m)) (k:ah m):=
 if k=.inr (ix m 1) then al b else
  if k=.inr (ix m 3)∨k=.inr (ix m 4) then [] else a k
def aa{m:H}(d:qZ5) (b:qZ1 (ah m)) (u v a:H) (w:H0):=
 fQ.aa (qW m) (uM d b) d.length u v a w
def uo (d:qZ5) (u v:H):=
 if bS d v=bS d u then compare v u else compare (bS d v) (bS d u)
def delta (d:qZ5) (u v:H):=if uo d u v=.lt then 1 else 0
def uO (d:qZ5) (i:H):=2*((al (d.take i)).length+bS d i)+2
def qY (d:qZ5) (u v:H):=
 uO d v+uO d u+(2*min (bS d v) (bS d u)+2)+(bS d v+1)+(bS d u+1)
def pI (d:qZ5) (u v:H):=
 qY d u v+(if bS d v=bS d u then 2*min v u+2 else 0)+1
lemma CB (d:qZ5) (v:Z d.length):bS d v.val=d.get v:=by
 simp [bS]
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
private lemma w4{m:H}(d:qZ5) (c:qZ1 (ah m)) (u v:Z d.length)
  (a:H) (w:H0):(next (Sc (aj m)))^[pI d u v]
   (Y (cfg (.a6 .iF) (aa d c u v a w)))=
   Y (cfg (.bG .dL) (aa d c u v (a+delta d u v) w)):=by
  let s := aa d c u v a w
  have g := iP.CA (aj m) (gS m) ak.a6 nq
    (fun _ => rfl) s d v u rfl rfl rfl rfl rfl rfl
  have e : (next (Sc (aj m)))^[qY d u v] (Y (cfg (.a6 .iF) s)) =
      Y (cfg (nq (compare (bS d v) (bS d u))) s) := by
    simp only [qY, uO, CB]
    exact g
  have i := d3.g2 (aj m) (xM m) ak.ids ak.uR
    ak.eE rfl (fun _ => rfl) s v.val u.val rfl rfl rfl
  have f : Sb s (.inr (ix m 0)) (aL :: af a) = aa d c u v (a+1) w := by
    change Sb s (qW m 4) (af (a+1)) = _
    funext k
    by_cases l : k = qW m 4 <;> simp [s, aa, fQ.aa, Sb, l]
  have acc : s (.inr (ix m 0)) = af a := rfl
  have j (o : Ordering) : (next (Sc (aj m)))^[1] (Y (cfg (.eE o) s)) =
      Y (cfg (.bG .dL) (aa d c u v (a + if o = .lt then 1 else 0) w)) := by
    cases o <;> simp [next, cfg, Sc, aj, Sd, an, acc, f, s]
  by_cases h : bS d v = bS d u
  · have b : nq (compare (bS d v) (bS d u)) = .ids := by simp [nq, h]
    rw [b] at e
    have z := seq (seq e i) (j (compare v.val u.val))
    simp only [pI, delta, uo, h, if_true] at z ⊢
    exact z
  · have b : nq (compare (bS d v) (bS d u)) = .eE (compare (bS d v) (bS d u)) := by
      simp [nq, h]
    rw [b] at e
    have z := seq e (j (compare (bS d v) (bS d u)))
    simp only [pI, delta, uo, h, if_false, UV] at z ⊢
    exact z
lemma Hb (d:qZ5) (u v:H):delta d u v=
  (if decide (bS d v<bS d u∨(bS d v=bS d u∧v<u)) then 1 else 0):=by
 by_cases h:bS d v=bS d u<;>simp [delta,uo,h,Tq]
def c5 (d:qZ5):=fQ.rZ d.length (pI d) (delta d)
def bF (n a:H):=n^2*(8*a+2*n+3)+4*n^2+8*n+3
lemma h8 (d:qZ5):c5 d<=bF d.length (al d).length:=by
  apply fQ.Cm
  · intro u hu v hv
    have a := iP.d4 d ⟨v,hv⟩ ⟨u,hu⟩
    have h : qY d u v <= 8*(al d).length := by
      simpa only [qY, uO, iP.ba, iP.jj,
    <-CB] using a
    unfold pI
    split <;> omega
  · intro u _ v _; unfold delta; split <;> decide
lemma uL{m:H}(d:qZ5) (b:qZ1 (ah m)) (w:H0):
  (next (aC m).step)^[c5 d] (Y (cfg (.bG .ao) (aa d b 0 0 0 w)))=
   Y (cfg (.bG .ag) (aa d b 0 0 0
    (al (dI.lu d.length (bS d))++w))):=by
 have c:=fQ.Cn (aj m) (qW m) ak.bG (.a6 .iF)
  (fun _ _=>rfl) (uM d b) d.length (pI d) (delta d)
  (fun _ hu _ hv a z=>w4 d b ⟨_,hu⟩ ⟨_,hv⟩ a z) w
 have f:(Sx d.length).map (fQ.aZ d.length (delta d))=
   dI.lu d.length (bS d):=by
  have e:delta d=(fun u v=>if decide (bS d v<bS d u∨
    (bS d v=bS d u∧v<u)) then 1 else 0):=funext fun u=>funext fun v=>Hb d u v
  rw [e]
  rfl
 rw [f] at c
 exact c
def Ni{m:H}(d:qZ5) (a:qZ1 (ah m)) (w:H0):
  Sa (aC m).step (cfg (.bG .ao) (aa d a 0 0 0 w))
   (Y (cfg (.bG .ag) (aa d a 0 0 0
    (al (dI.lu d.length (bS d))++w)))) (bF d.length (al d).length):=
 ⟨⟨_,uL d a w⟩,h8 d⟩
def Fi{m:H}{K L:Type}[DecidableEq K] (c:ah m ≃ K)
  (M:L->ay K L) (b:ak->L)
  (e:∀ pc,pc≠.bG .ag->M (b pc)=bW.bd c b (aj m pc))
  (d:qZ5) (a:qZ1 (ah m)) (w:H0):
  Sa (Sc M) (cfg (b (.bG .ao)) (aa d a 0 0 0 w∘c.symm))
   (Y (cfg (b (.bG .ag)) (aa d a 0 0 0
    (al (dI.lu d.length (bS d))++w)∘c.symm)))
   (bF d.length (al d).length):=
 bW.eY c b (aj m) M (.bG .ag) rfl e _ _ rfl (Ni d a w)
end c3
end
section
namespace iw
open Turing Computability
open a7 (aQ ay af)
open bf (cfg)
open bJ (al)
open bX (aS)
open b3 (next)
abbrev ah:=c3.ah
abbrev vL:=dv.ak
abbrev DW:=c3.ak
abbrev ak:=vL⊕DW
def tO:vL->ak
 | .bG .ag=>.inr (.bG .ao)
 | l=>.inl l
def aj (m:H):ak->ay (ah m) ak
 | .inl l=>bW.bd (Sq _) tO (dv.aj (m+3) l)
 | .inr l=>bW.bd (Sq _) Tg (c3.aj m l)
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inr (c3.ix m 2)
 Γ _:=aQ
 Λ:=ak
 main:=.inl (.bG .ao)
 σ:=Bool
 initialState:=false
 m:=aj m
def tU{m:H}(b:H0) (a:Z (m+5)->H0) (i:Z (m+5)):=
 if i=c3.ix m 2 then b else
  if i=c3.ix m 3∨i=c3.ix m 4 then [] else a i
def aa{m n:H}(a:qZ2 n) (b:H0) (c:Z (m+5)->H0)
 (d e:H0):=dv.aa (m:=m+3) a b (tU e c) 0 0 0 d
lemma Cz {m n : H} (a : qZ2 n) (b : H0)
    (c : Z (m+5) -> H0) (e : H0) :
    let d := dv.dK a
    c3.aa d (aa a b c (al d) []) 0 0 0 e =
      aa a b c (al d) e := by
  dsimp only
  funext k
  rcases k with s | i
  · cases s <;> first | rfl | exact congrArg af (dv.tP a)
  · let d := dv.dK a
    change (if Tg i = (Tg (c3.ix m 0) : ah m) then af 0 else
        if Tg i = (Tg (c3.ix m 2) : ah m) then e else
          c3.uM d (aa a b c (al d) []) (.inr i)) =
      dv.f1 (m := m+3) 0 (al d) (tU e c) i
    have h₀ : dv.ix (m+3) 0 = c3.ix m 0 := rfl
    have h₁ : dv.ix (m+3) 1 = c3.ix m 1 := rfl
    by_cases p₀ : i = c3.ix m 0
    · subst i; rfl
    by_cases p₁ : i = c3.ix m 1
    · subst i; rfl
    by_cases p₂ : i = c3.ix m 2
    · subst i; rfl
    by_cases p₃ : i = c3.ix m 3
    · subst i; rfl
    by_cases p₄ : i = c3.ix m 4
    · subst i; rfl
    simp [c3.uM, aa, dv.aa, b5.aa,
      dv.f1, tU, h₀, h₁, p₀, p₁, p₂, p₃, p₄]
def ba{n:H}(a:qZ2 n):=
 dv.c5 a+c3.c5 (dv.dK a)
def bF (n:H):=13*n^4+14*n^3+12*n^2+16*n+6
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
lemma d4{n:H}(a:qZ2 n):ba a<=bF n:=by
 have b:=dv.h8 a
 have d:=c3.h8 (dv.dK a)
 rw [dv.tP] at d
 have c:c3.bF n (al (dv.dK a)).length<=
   c3.bF n (n*(n+1)):=by
  unfold c3.bF
  gcongr
  exact dv.jZ a
 calc
  _<=dv.bF n+c3.bF n (n*(n+1)):=
   SJ b (d.trans c)
  _=_:=by unfold dv.bF c3.bF bF;ring
lemma EJ{m n:H}(a:qZ2 n) (b:H0)
  (e:Z (m+5)->H0) (c:H0):
  (next (aC m).step)^[ba a] (Y (cfg (Sum.inl (.bG .ao):ak) (aa a b e [] c)))=
   Y (cfg (Tg (.bG .ag):ak) (aa a b e (al (dv.dK a))
    (al (dI.e9 n (aS a))++c))):=by
 let d:=dv.dK a
 let f:=aa a b e (al d) []
 have i (pc:vL) (h:pc≠.bG .ag):aj m (tO pc)=
   bW.bd (Sq _) tO (dv.aj (m+3) pc):=by
  cases pc with
  | bG s=>cases s<;>first | rfl | contradiction
  | _=>rfl
 let pass₁:=dv.E9 (m:=m+3) a b (tU c e)
  (Sq (ah m)) (aj m) tO i []
 have first:(next (Sc (aj m)))^[dv.c5 a]
   (Y (cfg (Sum.inl (.bG .ao):ak) (aa a b e [] c)))=
   Y (cfg (Tg (.bG .ao):ak) (aa a b e (al d++[]) c)):=pass₁.evals_in_steps
 rw [Sj] at first
 let pass₂:=c3.Fi (Sq (ah m)) (aj m)
  Tg (fun _ _=>rfl) d f c
 have g:(next (Sc (aj m)))^[c3.c5 d]
   (Y (cfg (Tg (.bG .ao):ak) (c3.aa d f 0 0 0 c)))=
   Y (cfg (Tg (.bG .ag):ak) (c3.aa d f 0 0 0
    (al (dI.lu d.length (ch.bS d))++c))):=pass₂.evals_in_steps
 dsimp only [d,f] at g
 rw [Cz,Cz,dv.tP,
  <-dv.EK a] at g
 exact seq first g
def EL{m n:H}(a:qZ2 n) (b:H0)
  (c:Z (m+5)->H0) (d:H0):Sa (aC m).step
   (cfg (Sum.inl (.bG .ao):ak) (aa a b c [] d))
   (Y (cfg (Tg (.bG .ag):ak) (aa a b c (al (dv.dK a))
    (al (dI.e9 n (aS a))++d)))) (bF n):=
 ⟨⟨_,EJ a b c d⟩,d4 a⟩
def E3{m n:H}{K L:Type}[DecidableEq K] (d:ah m ≃ K)
  (M:L->ay K L) (c:ak->L)
  (g:∀ pc,pc≠.inr (.bG .ag)->M (c pc)=bW.bd d c (aj m pc))
  (a:qZ2 n) (b:H0) (e:Z (m+5)->H0) (f:H0):
  Sa (Sc M) (cfg (c (.inl (.bG .ao))) (aa a b e [] f∘d.symm))
   (Y (cfg (c (.inr (.bG .ag))) (aa a b e (al (dv.dK a))
    (al (dI.e9 n (aS a))++f)∘d.symm))) (bF n):=
 bW.eY d c (aj m) M (.inr (.bG .ag)) rfl g _ _ rfl
  (EL a b e f)
end iw
end
section
namespace fT
open Computability Turing
open a7 (aQ ay af)
open bf (cfg)
open dV (fB aq dd j5)
open hF (dz dy)
open jv (dJ eH)
open bJ (al)
open bX (aS aE)
abbrev ah:=fS.ah⊕Z 9
abbrev ak:=fS.ak⊕iw.ak
abbrev ag:ak:=.inr (.inr (.bG .ag))
abbrev nF:ah:=.inr 6
abbrev lk:ah:=.inr 7
def ij (l:fS.ak):ak:=
 if l=fS.iy .ag then .inr (.inl (.bG .ao)) else .inl l
def EH:iw.ah 8->ah
 | .inl .cD=>.inr 0
 | .inl .bm=>.inl (.inl e6.k9)
 | .inl .cV=>.inr 1
 | .inl .aO=>.inl (.inl e6.iZ)
 | .inl .aD=>.inl (.inl none)
 | .inl .row=>.inr 2
 | .inl .cz=>.inr 3
 | .inl .kG=>.inr 4
 | .inr i=>match i.val with
  | 0=>.inr 5 | 1=>nF | 2=>lk | 3=>.inr 8
  | 4=>.inl (.inl (Y none))
  | 5=>.inl (.inl e6.mT)
  | 6=>.inl (.inl e6.mH)
  | 7=>.inl (.inr 0) | 8=>.inl (.inr 1) | 9=>.inl (.inr 2)
  | 10=>.inl (.inr 3) | 11=>.inl (.inr 4) | _=>.inl (.inr 5)
def EI:ah->iw.ah 8
 | .inl (.inl none)=>.inl .aD
 | .inl (.inl (Y none))=>.inr 4
 | .inl (.inl (Y (Y i)))=>match i.val with
  | 0=>.inl .bm | 1=>.inl .aO | 2=>.inr 5 | _=>.inr 6
 | .inl (.inr i)=>match i.val with
  | 0=>.inr 7 | 1=>.inr 8 | 2=>.inr 9
  | 3=>.inr 10 | 4=>.inr 11 | _=>.inr 12
 | .inr i=>match i.val with
  | 0=>.inl .cD | 1=>.inl .cV | 2=>.inl .row
  | 3=>.inl .cz | 4=>.inl .kG | 5=>.inr 0
  | 6=>.inr 1 | 7=>.inr 2 | _=>.inr 3
def wu:iw.ah 8 ≃ ah where
 toFun:=EH
 invFun:=EI
 left_inv:=by decide
 right_inv:=by decide
def aj:ak->ay ah ak
 | .inl s=>dd ij (fS.aj s)
 | .inr s=>bW.bd wu Tg (iw.aj 8 s)
def aC:FinTM2 where
 K:=ah
 k₀:=.inl (.inl e6.k9)
 k₁:=lk
 Γ _:=aQ
 Λ:=ak
 main:=.inl (.inl (.aF .n2))
 σ:=Bool
 initialState:=false
 m:=aj
def aU (a b x y k t:H) (i:Z 13):H0:=
 match i.val with
 | 5=>af a | 6=>af b | 7=>af x | 8=>af y
 | 10=>af k | 11=>af t | _=>[]
def aa (c:H0) (n a b x y k t:H) (d e:H0):qZ1 ah:=
 aq (fS.aa c n a b x y k t)
  (fun i=>match i.val with | 6=>d | 7=>e | _=>[])
lemma zV{n:H}(c:qZ2 n) (a b x y k t:H) (d r:H0):
  iw.aa (m:=8) c [] (aU a b x y k t) d r∘wu.symm=
   aa (aS c) n a b x y k t d r:=by
  funext p
  rcases p with (h | i) | j
  · rcases h with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
private lemma ry (w:H0):
  initList aC w=fB ij (fun _:Z 9=>[])
   (initList fS.aC w):=by
  unfold initList fB
  congr 1
  funext p
  rcases p with (h | i) | j
  · rcases h with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  · rfl
  · rfl
private lemma gZ (c:H0) (n a b x y k t:H):
  fB ij (fun _:Z 9=>[]) (fS.aG
   (fS.iy .ag) c n a b x y k t)=
   cfg (Tg (.inl (.bG .ao)):ak) (aa c n a b x y k t [] []):=by
 unfold fB cfg
 congr 1
 funext p
 rcases p with h | i
 · rfl
 · fin_cases i<;>rfl
def result (a b:H){n:H}(c:qZ2 n):aC.Cfg:=
 let x:=dz a
 let y:=dy b
 cfg ag (aa (aS c) n a b x y (dJ x y) (eH x y)
  (al (dv.dK c)) (al (dI.e9 n (aS c))))
noncomputable def sy (a b:H){n:H}(d:qZ2 n):
  Sa aC.step (initList aC (aE a b d)) (Y (result a b d))
   (8*(aE a b d).length+4*(a+b)+fS.pK a b+
    iw.bF n):=by
 have f (l:fS.ak) (hl:l≠fS.iy .ag):
   aj (ij l)=dd ij (fS.aj l):=by
  simp [ij,hl,aj]
 have g:=j5 ij (fun _:Z 9=>[])
  fS.aj aj (fS.iy .ag)
  rfl f _ _ rfl (fS.Mr a b d)
 rw [ry]
 let x:=dz a
 let y:=dy b
 have e:=iw.E3 wu aj Tg (fun _ _=>rfl)
  d [] (aU a b x y (dJ x y) (eH x y)) []
 rw [Sj,zV,zV] at e
 rw [Sk _ (iw.bF n)]
 apply Sp aC.step _ _ _ _ _ g
 exact Eq.mpr (congrArg (fun c:aC.Cfg=>Sa aC.step c
  (Y (result a b d)) (iw.bF n))
  (gZ (aS d) n a b x y (dJ x y) (eH x y))) e
noncomputable def dt (a b:H):qZ6:=
 SW 27*TA^2+SW 36*TA+
  SW (4*(a+b)+fS.pK a b+6)
lemma lG (a b:H){n:H}(c:qZ2 n):
  8*(aE a b c).length+4*(a+b)+fS.pK a b+
   iw.bF n<=(dt a b).eval (aE a b c).length:=by
 let N:=(aE a b c).length
 have d:n^2<=N:=bX.uw a b c
 have e:n<=N:=bX.y2 a b c
 have g:n^3<=N^2:=by
  calc n^3=n^2*n:=by ring
    _<=N*N:=UX d e
    _=N^2:=by ring
 have f:n^4<=N^2:=by
  calc n^4=(n^2)^2:=by ring
    _<=N^2:=TE d 2
 simp only [dt,Tc,Uv,TF,
  TQ,TR,iw.bF]
 change 8*N+4*(a+b)+_+(13*n^4+14*n^3+12*n^2+16*n+6)<=27*N^2+36*N+_
 omega
end fT
end
section
namespace kc
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cJ cfg)
open f8 (bU aq)
open d3 (eT eW)
open cy (bB)
open b3 (next bI)
open dI (fE)
inductive ak where
 | cmp (di:Bool) | aR (di:Bool) (o:Ordering)
 | dec | inc | clear | aA | c4 | ag
 deriving DecidableEq,Fintype
def cq:Bool->Ordering->ak
 | false,.lt=>.cmp true
 | false,.eq=>.clear
 | false,.gt=>.dec
 | true,.lt=>.ag
 | true,.eq | true,.gt=>.inc
variable{K Λ:Type}[DecidableEq K]
def kY (p:bU K) (s:Bool):AddPorts K where
 src:=p 0
 dst:=p (if s then 3 else 1)
 tmp:=p 2
 sd:=p.injective.ne (by cases s<;>decide)
 ts:=p.injective.ne (by decide)
 td:=p.injective.ne (by cases s<;>decide)
def bY (p:bU K):AddPorts K:=
 ⟨p 3,p 0,p 2,p.injective.ne (by decide),p.injective.ne (by decide),p.injective.ne (by decide)⟩
def ax (p:bU K) (a:ak->Λ):ak->ay K Λ
 | .cmp s=>eT (kY p s) (a (.cmp s)) (fun o=>a (.aR s o))
 | .aR s o=>eW (kY p s) (a (.aR s o)) (a (cq s o))
 | .dec=>.pop (p 0) (fun _ _=>false) (an (a (.cmp true)))
 | .inc=>.push (p 0) (fun _=>aL) (an (a .ag))
 | .clear=>a9.bR (p 0) (a .clear) (a .aA)
 | .aA=>cJ (bY p) (a .aA) (a .c4)
 | .c4=>bB (p 2) (p 3) (a .c4) (a .ag)
 | .ag=>.halt
def cI (M:Λ->ay K Λ) (p:bU K) (a:ak->Λ):=
 ∀ l,l≠.ag->M (a l)=ax p a l
def a5 (p:bU K) (a:qZ1 K) (b c x:H):=
 aq p a (af x) (af b) [] (af c)
lemma a4{α:Type*}{f:α->α}{u v w:α}{i j:H}(h:f^[i] u=v) (h':f^[j] v=w):
 f^[i+j] u=w:=by rw [Sk,Sf,h,h']
def jo (a x:H):=if x<a then x else x-1
def rS (a y:H):=if y<a then y else y+1
lemma u4 (a b x:H):fE a b x=if x=a then b else rS b (jo a x):=rfl
lemma OS{n b a x:H}(c:b<n) (d:a<n) (e:x<n):fE b a x<n:=by
 rw [u4]
 unfold rS jo
 split_ifs<;>omega
def rC (a y:H):=2*min y a+2+(if y<a then 0 else 1)
def bt (a b x:H):=(2*min x a+2)+
 (if x=a then (x+1)+(2*b+2) else (if x<a then 0 else 1)+rC b (jo a x))
lemma mb (b a x:H):bt b a x<=4*x+2*a+6:=by
 unfold bt rC jo
 split_ifs<;>omega
variable (M:Λ->ay K Λ) (p:bU K) (ab:ak->Λ) (ok:cI M p ab)
 (base:qZ1 K)
include ok in
private lemma tI (s:Bool) (a b x:H):
  (next (Sc M))^[2*min x (if s then b else a)+2]
   (Y (cfg (ab (.cmp s)) (a5 p base a b x)))=
   Y (cfg (ab (cq s (compare x (if s then b else a)))) (a5 p base a b x)):=by
 apply d3.g2 M (kY p s) _ _ _ (ok (.cmp s) (by simp))
  (fun o=>ok (.aR s o) (by simp))
 · simp [a5,kY]
 · cases s<;>simp [a5,kY]
 · simp [a5,kY]
include ok in
lemma Kt (b a y:H):
  (next (Sc M))^[rC a y] (Y (cfg (ab (.cmp true)) (a5 p base b a y)))=
   Y (cfg (ab .ag) (a5 p base b a (rS a y))):=by
  have d := tI M p ab ok base true b a y
  simp only [if_true] at d
  by_cases h : y < a
  · simpa [rC, rS, h, Sy, cq] using d
  · have c : cq true (compare y a) = .inc := by
      simp only [Sy, if_neg h]
      split <;> rfl
    rw [c] at d
    have e : (next (Sc M))^[1] (Y (cfg (ab .inc) (a5 p base b a y))) =
        Y (cfg (ab .ag) (a5 p base b a (y+1))) := by
      simp [next, cfg, Sc, ok .inc (by decide), ax, Sd, an, a5, af, Sg]
    simpa [rC, rS, h] using a4 d e
private lemma o8 (p:bU K) (a:qZ1 K) (c b x:H):
  (bY p).aq (a5 p a c b 0) (af b) (af x) []=a5 p a c b x:=by
 funext z
 by_cases d:z=p 0
 · subst z;simp [bY,AddPorts.aq,bI,a5]
 by_cases f:z=p 2
 · subst z;simp [bY,AddPorts.aq,bI,a5]
 by_cases e:z=p 3
 · subst z;simp [bY,AddPorts.aq,bI,a5]
 simp [bY,AddPorts.aq,bI,a5,aq,Sb,d,f,e]
include ok in
lemma OQ (a b x : H) :
    (next (Sc M))^[bt a b x] (Y (cfg (ab (.cmp false)) (a5 p base a b x))) =
      Y (cfg (ab .ag) (a5 p base a b (fE a b x))) := by
  have c := tI M p ab ok base false a b x
  simp only [SC, if_false] at c
  by_cases k : x=a
  · subst x
    have h : cq false (compare a a) = .clear := by simp [cq]
    rw [h] at c
    have i := a9.da M (p 0) (ab .clear) (ab .aA)
      (ok .clear (by decide)) (a5 p base a b a)
    change (next (Sc M))^[((a5 p base a b a) (p 0)).length+1]
      (Y (cfg (ab .clear) (a5 p base a b a))) =
        Y (cfg (ab .aA) (Sb (a5 p base a b a) (p 0) [])) at i
    have d : (next (Sc M))^[a+1] (Y (cfg (ab .clear) (a5 p base a b a))) =
        Y (cfg (ab .aA) (a5 p base a b 0)) := by simpa [a5, af] using i
    have j := bf.ke M (bY p) (ab .aA) (ab .c4) (ab .ag)
      (ok .aA (by decide)) (ok .c4 (by decide)) (a5 p base a b 0) b 0
    simp only [Si, o8] at j
    simpa [bt,u4] using a4 c (a4 d j)
  · have f := Kt M p ab ok base a b (jo a x)
    by_cases e : x < a
    · have h : cq false (compare x a) = .cmp true := by simp [Sy, e, cq]
      rw [h] at c
      simp only [jo, if_pos e] at f
      simpa [bt, k, e, jo, u4] using a4 c f
    · have l : a < x := by omega
      simp only [Sy, if_neg e, if_pos l, cq] at c
      have g : (next (Sc M))^[1] (Y (cfg (ab .dec) (a5 p base a b x))) =
          Y (cfg (ab (.cmp true)) (a5 p base a b (x-1))) := by
        cases x with
        | zero => omega
        | succ x => simp [next,cfg,Sc,ok .dec (by decide),ax,Sd,an,a5,af,Sg]
      simp only [jo, if_neg e] at f
      simpa [bt, k, e, jo, u4] using a4 c (a4 g f)
end kc
end
section
namespace kQ
open Computability Turing
open a7 (aQ ay af aL an)
open bJ (a0 al)
open f8 (bU aq)
open bf (cfg)
open b3 (next)
open kc (a4)
open dI (er fE)
open ch (bS aB)
inductive bb where
 | cY | a8 | old | pos | src | rev | out | tmp deriving DecidableEq
instance:Fintype bb where
 elems:={.cY,.a8,.old,.pos,.src,.rev,.out,.tmp}
 complete x:=by cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
abbrev zk:=kc.ak
inductive ak where
 | a6 | jY | cX | ec | cW | pV (l:zk) | dO | clean | ag
 deriving DecidableEq,Fintype
private def yj:Z 4 ↪ bb:=⟨![.cY,.src,.rev,.old],by decide⟩
def OP:Z 4 ↪ bb:=⟨![.pos,.old,.tmp,.a8],by decide⟩
def gS (m:H):bU (ah m):=yj.trans SR
def u3 (m:H):bU (ah m):=OP.trans SR
def yG:zk->ak
 | .ag=>.dO
 | l=>.pV l
def ax{b:Type}(m:H) (a:ak->b):ak->ay (ah m) b
 | .a6=>bJ.lr (gS m) (a .a6) (a .jY)
 | .jY=>bJ.de (gS m) (a .jY) (a .cX)
 | .cX=>ck.c6 (.inl .src) (an (a .ec)) fun s=>
  .push (.inl .rev) (fun _=>s) (an (a .cX))
 | .ec=>.pop (.inl .rev) (fun _ s=>s.isSome) (.branch id
  (.push (.inl .src) (fun _=>.comma) (.push (.inl .out) (fun _=>.comma) (an (a .cW))))
  (an (a .clean)))
 | .cW=>.peek (.inl .rev) (fun _ s=>decide (s=Y aL)) (.branch id
  (.pop (.inl .rev) (fun _ _=>false)
   (.push (.inl .src) (fun _=>aL) (.push (.inl .pos) (fun _=>aL) (an (a .cW)))))
  (an (a (.pV (.cmp false)))))
 | .pV l=>kc.ax (u3 m) (fun s=>a (yG s)) l
 | .dO=>.pop (.inl .pos) (fun _ s=>s.isSome) (.branch id
  (.push (.inl .out) (fun _=>aL) (an (a .dO))) (an (a .ec)))
 | .clean=>a9.bR (.inl .old) (a .clean) (a .ag)
 | .ag=>.halt
def cI{a:Type}(M:a->ay (ah m) a) (b:ak->a):=
 ∀ l,l≠.ag->M (b l)=ax m b l
def aa{m:H}(u a8 b a src d c:H0) (e:qZ1 (Z m)):
  qZ1 (ah m)
 | .inl .cY=>u
 | .inl .a8=>a8
 | .inl .old=>b
 | .inl .pos=>a
 | .inl .src=>src
 | .inl .rev=>d
 | .inl .out=>c
 | .inl .tmp=>[]
 | .inr i=>e i
section Bank
variable{m:H}(u a8 old pos src rev out:H0) (ai:qZ1 (Z m))
@[simp] private lemma QN:aa u a8 old pos src rev out ai (.inl .old)=old:=rfl
@[simp] private lemma RJ (w:H0):
  Sb (aa u a8 old pos src rev out ai) (.inl .old) w=aa u a8 w pos src rev out ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma QO:aa u a8 old pos src rev out ai (.inl .pos)=pos:=rfl
@[simp] private lemma RK (w:H0):
  Sb (aa u a8 old pos src rev out ai) (.inl .pos) w=aa u a8 old w src rev out ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma A9:aa u a8 old pos src rev out ai (.inl .src)=src:=rfl
@[simp] private lemma Dk (w:H0):
  Sb (aa u a8 old pos src rev out ai) (.inl .src) w=aa u a8 old pos w rev out ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma xm:aa u a8 old pos src rev out ai (.inl .rev)=rev:=rfl
@[simp] private lemma yF (w:H0):
  Sb (aa u a8 old pos src rev out ai) (.inl .rev) w=aa u a8 old pos src w out ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma IH:aa u a8 old pos src rev out ai (.inl .out)=out:=rfl
@[simp] private lemma Di (w:H0):
  Sb (aa u a8 old pos src rev out ai) (.inl .out) w=aa u a8 old pos src rev w ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
end Bank
def aW{m Λ}(l:Λ) (u a8 b a:H) (src d c:H0) (e:qZ1 (Z m)):=
 cfg l (aa (af u) (af a8) (af b) (af a) src d c e)
private lemma uQ{m:H}(u a8 b:H) (src a:H0) (c:qZ1 (Z m)):
  aq (gS m) (aa (af u) (af a8) [] [] [] [] a c) (af u) src [] (af b)=
   aa (af u) (af a8) (af b) [] src [] a c:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma OR{m:H}(u a8 b a:H) (src d c:H0)
  (e:qZ1 (Z m)):
  kc.a5 (u3 m) (aa (af u) [] [] [] src d c e) b a8 a=
   aa (af u) (af a8) (af b) (af a) src d c e:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
def c0 (a:qZ5):=a.flatMap fun x=>.comma::af x
private lemma sh (a:qZ5):(al a).reverse=c0 a.reverse:=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp [ih,c0,a0,af]
private lemma ot (a:H) (b:H0):af a++aL::b=af (a+1)++b:=by
 unfold af
 rw [SE,Sh]
 rfl
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ) (ok:cI M ab)
 (ai:qZ1 (Z m))
include ok in
private lemma yl (b:qZ5) (i:Z b.length) (a8:H) (a:H0):
  (next (Sc M))^[2*((al (b.take i)).length+b[i])+2]
   (Y (aW (ab .a6) i a8 0 0 (al b) [] a ai))=
   Y (aW (ab .cX) i a8 b[i] 0 (al b) [] a ai):=by
 have h:=bJ.sg M (gS m) (ab .a6) (ab .jY) (ab .cX)
  (ok .a6 (by decide)) (ok .jY (by decide)) (aa (af i) (af a8) [] [] [] [] a ai)
  b i i.isLt 0
 simp only [Si,uQ] at h
 exact h
include ok in
private lemma yx (u a8 a x:H) (src c b:H0):
  (next (Sc M))^[kc.bt a a8 x]
   (Y (aW (ab (.pV (.cmp false))) u a8 a x src c b ai))=
   Y (aW (ab .dO) u a8 a (fE a a8 x) src c b ai):=by
 have d:kc.cI M (u3 m) (fun s=>ab (yG s)):=by
  intro l hl
  cases l<;>first | exact ok (.pV _) (by simp) | contradiction
 have h:=kc.OQ M (u3 m) (fun s=>ab (yG s)) d
  (aa (af u) [] [] [] src c b ai) a a8 x
 simp only [OR] at h
 exact h
include ok in
private lemma rk (u a8 c:H) (src a d:H0):
  (next (Sc M))^[src.length+1] (Y (aW (ab .cX) u a8 c 0 src a d ai))=
   Y (aW (ab .ec) u a8 c 0 [] (src.reverse++a) d ai):=by
 induction src generalizing a with
 | nil=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
 | cons z zs ih=>
  have h:next (Sc M) (Y (aW (ab .cX) u a8 c 0 (z::zs) a d ai))=
    Y (aW (ab .cX) u a8 c 0 zs (z::a) d ai):=by
   cases z with
   | bit b=>cases b<;>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
   | _=>simp [aW,next,cfg,Sc,ok .cX (by decide),ax,ck.c6,Sd,an]
  rw [Sl,Se,h,ih]
  simp
include ok in
private lemma qP (u a8 b x:H) (d:qZ5) (a:H) (src c:H0):
  (next (Sc M))^[x+1]
   (Y (aW (ab .cW) u a8 b a src (af x++c0 d) c ai))=
   Y (aW (ab (.pV (.cmp false))) u a8 b (a+x) (af x++src) (c0 d) c ai):=by
 induction x generalizing a src with
 | zero=>
  cases d<;>simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,c0]
 | succ x ih=>
  have h:next (Sc M) (Y (aW (ab .cW) u a8 b a src (af (x+1)++c0 d) c ai))=
    Y (aW (ab .cW) u a8 b (a+1) (aL::src) (af x++c0 d) c ai):=by
   simp [aW,next,cfg,Sc,ok .cW (by decide),ax,Sd,an,af,Sg]
  rw [Se,h,ih,ot,show a+1+x=a+(x+1) by omega]
include ok in
private lemma y6 (u a8 b x:H) (src c a:H0):
  (next (Sc M))^[x+1] (Y (aW (ab .dO) u a8 b x src c a ai))=
   Y (aW (ab .ec) u a8 b 0 src c (af x++a) ai):=by
 induction x generalizing a with
 | zero=>simp [aW,next,cfg,Sc,ok .dO (by decide),ax,Sd,an,af]
 | succ x ih=>
  have h:next (Sc M) (Y (aW (ab .dO) u a8 b (x+1) src c a ai))=
    Y (aW (ab .dO) u a8 b x src c (aL::a) ai):=by
   simp [aW,next,cfg,Sc,ok .dO (by decide),ax,Sd,an,af,Sg]
  rw [Se,h,ih,ot]
def gy (a a8 x:H):=((1+(x+1))+kc.bt a a8 x)+(fE a a8 x+1)
def fj (a a8:H) (b:qZ5):=(b.map (gy a a8)).sum+1
include ok in
private lemma rh (u a8 a:H) (c:qZ5) (src b:H0):
  (next (Sc M))^[fj a a8 c]
   (Y (aW (ab .ec) u a8 a 0 src (c0 c) b ai))=
   Y (aW (ab .clean) u a8 a 0 (al c.reverse++src) []
    (al (c.reverse.map (fE a a8))++b) ai):=by
 induction c generalizing src b with
 | nil=>simp [fj,c0,aW,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
 | cons x xs ih=>
  let z:=fE a a8 x
  have i:(next (Sc M))^[1] (Y (aW (ab .ec) u a8 a 0 src (c0 (x::xs)) b ai))=
    Y (aW (ab .cW) u a8 a 0 (.comma::src) (af x++c0 xs) (.comma::b) ai):=by
   simp [c0,aW,next,cfg,Sc,ok .ec (by decide),ax,Sd,an]
  have d:=qP M ab ok ai u a8 a x xs 0 (.comma::src) (.comma::b)
  simp only [Si] at d
  have e:=yx M ab ok ai u a8 a x (af x++.comma::src) (c0 xs) (.comma::b)
  have g:=y6 M ab ok ai u a8 a z (af x++.comma::src) (c0 xs) (.comma::b)
  have f:=ih (af x++.comma::src) (af z++.comma::b)
  have h:=a4 (a4 (a4 (a4 i d) e) g) f
  simpa [fj,gy,a0,z,Sh,SH] using h
include ok in
lemma FT (u a8 a:H) (src b:H0):
  (next (Sc M))^[a+1] (Y (aW (ab .clean) u a8 a 0 src [] b ai))=
   Y (aW (ab .ag) u a8 0 0 src [] b ai):=by
 have h:=a9.da M (.inl .old) (ab .clean) (ab .ag) (ok .clean (by decide))
  (aa (af u) (af a8) (af a) [] src [] b ai)
 simpa [aW,cfg,a9.aG,af] using h
def bt (b:qZ5) (i:Z b.length) (a8:H):=
 let a:=b[i]
 let c:=2*((al (b.take i)).length+a)+2
 ((c+((al b).length+1))+fj a a8 b.reverse)+(a+1)
include ok in
lemma NA (a:qZ5) (i:Z a.length) (a8:H) (b:H0):
  (next (Sc M))^[bt a i a8] (Y (aW (ab .a6) i a8 0 0 (al a) [] b ai))=
   Y (aW (ab .ag) i a8 0 0 (al a) [] (al (er a i a8)++b) ai):=by
 have r:=yl M ab ok ai a i a8 b
 have f:=rk M ab ok ai i a8 a[i] (al a) [] b
 rw [Sj,sh] at f
 have c:=rh M ab ok ai i a8 a[i] a.reverse [] b
 simp only [SN,Sj] at c
 have d:=FT M ab ok ai i a8 a[i] (al a) (al (a.map (fE a[i] a8))++b)
 simpa [bt,er,bS,i.isLt] using a4 (a4 (a4 r f) c) d
private lemma sx (n a a8:H) (e:a<n) (g:a8<n) (b:qZ5)
  (d:∀ x∈b,x<n):fj a a8 b≤b.length*(8*n+9)+1:=by
 induction b with
 | nil=>simp [fj]
 | cons x b ih=>
  have f:=d x (by simp)
  have h:=kc.OS e g f
  have i:=kc.mb a a8 x
  have c:=ih (fun y hy=>d y (by simp [hy]))
  simp only [fj,SG,Tr,Sl,SF] at c ⊢
  unfold gy at c ⊢
  omega
lemma mb (n:H) (a:qZ5) (c:a.length=n) (i:Z a.length) (a8:H)
  (g:a8<n) (b:∀ x∈a,x<n):bt a i a8≤11*n^2+10*n+3:=by
 have e:=b a[i] (List.getElem_mem ..)
 have r:=sx n a[i] a8 e g a.reverse (fun x hx=>b x (List.mem_reverse.mp hx))
 rw [SL,show a.length*(8*n+9)=n*(8*n+9) from congrArg (·*(8*n+9)) c] at r
 have f:=b0.jZ a n b
 rw [c] at f
 have split:a.take i.val++a[i]::a.drop (i.val+1)=a:=by
  change a.take i.val++a[i.val]::a.drop (i.val+1)=a
  rw [<-Tb i.isLt,TK]
 have d:=congrArg (fun l=>(al l).length) split
 simp only [bJ.oa,bJ.jk,
  Su,bJ.k5] at d
 dsimp only [bt]
 nlinarith
include ok in
def wA{n:H}(a:qZ3 n) (u k:Z n) (b:H0):
  Sa (Sc M)
   (aW (ab .a6) u k 0 0 (al (aB a)) [] b ai)
   (Y (aW (ab .ag) u k 0 0 (al (aB a)) []
    (al (aB (bV.er a u k))++b) ai)) (11*n^2+10*n+3):=by
 have c:(aB a).length=n:=by simp [aB]
 let i:Z (aB a).length:=⟨u.val,by simpa only [c] using u.isLt⟩
 have d:=NA M ab ok ai (aB a) i k b
 have e:er (aB a) i.val k.val=aB (bV.er a u k):=
  dI.ym a u k
 rw [e] at d
 refine⟨⟨_,d⟩,mb n (aB a) c i k k.isLt ?_⟩
 intro x hx
 rw [aB,Va] at hx
 obtain⟨v,rfl⟩:=hx
 exact (a v).isLt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .src
 k₁:=.inl .out
 Γ _:=aQ
 Λ:=ak
 main:=.a6
 σ:=Bool
 initialState:=false
 m:=ax m id
def Lm{n m:H}(b:qZ3 n) (u k:Z n) (a:H0)
  (c:qZ1 (Z m)):Sa (aC m).step
   (aW ak.a6 u k 0 0 (al (aB b)) [] a c)
   (Y (aW ak.ag u k 0 0 (al (aB b)) []
    (al (aB (bV.er b u k))++a) c)) (11*n^2+10*n+3):=
 wA (ax m id) id (fun _ _=>rfl) c b u k a
end kQ
end
section
namespace eJ
open Turing Computability
open a7 (aQ ay aL af an)
open bf (cfg)
open bJ (al)
open bX (aS)
open b3 (next)
abbrev ah (m:H):=b5.ah (m+4)
abbrev bb:=b5.bb
abbrev j6:=b5.ak
abbrev DX:=iP.aN
def ko (m:H):Z 4 ↪ Z (m+4):=Vd (by omega)
private def yJ:Z 6 ↪ (bb⊕Z 4):=
 ⟨![.inl .cz,.inl .row,.inr 0,.inl .cV,.inr 1,.inr 2],by decide⟩
def pP (m:H):iP.bU (ah m):=
 yJ.trans ((SZ bb).sumMap (ko m))
inductive ak where
 | cD (pc:j6) | vh | cG (pc:DX) | eE (o:Ordering) | ag
 deriving DecidableEq,Fintype
def iz:j6->ak
 | .ag=>.vh
 | pc=>.cD pc
def aj (m:H):ak->ay (ah m) ak
 | .cD pc=>bW.bd (Sq _) iz
  (b5.aj (m+4) pc)
 | .vh=>.pop (.inl .aO) (fun _ s=>decide (s=Y (.bit true)))
  (.branch id (an (.cG .iF)) (an .ag))
 | .cG s=>iP.ax (pP m) ak.cG ak.eE s
 | .eE .lt=>.push (.inr (ko m 3)) (fun _=>aL) (an .ag)
 | .eE .eq | .eE .gt=>an .ag
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inr (ko m 3)
 Γ _:=aQ
 Λ:=ak
 main:=.cD .aA
 σ:=Bool
 initialState:=false
 m:=aj m
def f1{m:H}(c:qZ5) (a:H) (b:Z (m+4)->H0) (i:Z (m+4)):=
 if i=ko m 3 then af a else if i=ko m 0 then al c else
  if i=ko m 1∨i=ko m 2 then [] else b i
def aa{m:H}(n u v a:H) (e:qZ5) (c d:H0) (b:Z (m+4)->H0):=
 b5.aa n u v 0 c d (f1 e a b)
lemma MC{m:H}(n u v a:H) (r:qZ5) (e d:H0)
  (c:Z (m+4)->H0) (b:Bool):
  Sb (aa n u v a r e (.bit b::d) c) (.inl .aO) d=aa n u v a r e d c:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma MT{m:H}(n u v a:H) (r:qZ5) (c d:H0)
  (b:Z (m+4)->H0):
  Sb (aa n u v a r c d b) (.inr (ko m 3)) (aL::af a)=
   aa n u v (a+1) r c d b:=by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · by_cases e : i = ko m 3
    · subst i
      simp [Un, aa, b5.aa, f1, af, Sg]
    · rw [Ss (by simpa using e)]
      simp [aa, b5.aa, f1, e]
def wa (n u v:H):=5*(u*n+v)+4*u+7
private lemma wb{m n:H}(b:qZ2 n) (u v:Z n) (a:H) (r:qZ5)
  (d:H0) (c:Z (m+4)->H0):
  (next (Sc (aj m)))^[wa n u v]
   (Y (cfg (.cD .aA) (aa n u v a r (aS b) d c)))=
   Y (cfg .vh (aa n u v a r (aS b) (.bit (b u v)::d) c)):=by
 let e:=f1 r a c
 have f (l:j6) (h:l≠.ag):aj m (iz l)=
   bW.bd (Sq _) iz (b5.aj (m+4) l):=by
  cases l<;>first | rfl | contradiction
 let h:=bW.eY (Sq (ah m)) iz
  (b5.aj (m+4)) (aj m) .ag rfl f
  (b5.aG .aA n u v 0 (aS b) d e)
  (b5.aG .ag n u v 0 (aS b) (.bit (b u v)::d) e)
  rfl (b5.kU b u v d e)
 exact h.evals_in_steps
lemma PF{m:H}(n u v a:H) (r:qZ5) (e d:H0)
  (c:Z (m+4)->H0) (b:Bool):
  next (Sc (aj m)) (Y (cfg .vh (aa n u v a r e (.bit b::d) c)))=
   Y (cfg (if b then .cG .iF else .ag) (aa n u v a r e d c)):=by
 have f:aa n u v a r e (.bit b::d) c (.inl .aO)=.bit b::d:=rfl
 cases b<;>simp [next,cfg,Sc,aj,Sd,an,f,MC]
lemma Gi{m:H}(n u v a:H) (r:qZ5) (c d:H0)
  (b:Z (m+4)->H0) (o:Ordering):
  next (Sc (aj m)) (Y (cfg (.eE o) (aa n u v a r c d b)))=
   Y (cfg .ag (aa n u v (a+if o=.lt then 1 else 0) r c d b)):=by
 have e:aa n u v a r c d b (.inr (ko m 3))=af a:=by
  simp [aa,b5.aa,f1]
 cases o<;>simp [next,cfg,Sc,aj,Sd,an,e,MT]
def pO{n:H}(r:Z n->H) (v:Z n):Z (St r).length:=
 ⟨v.val,by simp⟩
lemma IJ{n:H}(r:Z n->H) (v:Z n):
 (St r).get (pO r v)=r v:=by simp [pO]
def yh{n:H}(r:Z n->H) (u v:Z n):=
 iP.ba (St r) (pO r v) (pO r u)
private lemma uL{m n:H}(r:Z n->H) (u v:Z n) (a:H) (c d:H0)
  (b:Z (m+4)->H0):
  (next (Sc (aj m)))^[yh r u v]
   (Y (cfg (.cG .iF) (aa n u v a (St r) c d b)))=
   Y (cfg (.eE (compare (r v) (r u))) (aa n u v a (St r) c d b)):=by
 let s:=aa n u v a (St r) c d b
 have h:=iP.CA (aj m) (pP m) .cG .eE (fun _=>rfl)
  s (St r) (pO r v) (pO r u) rfl rfl rfl rfl rfl rfl
 simp only [IJ] at h
 exact h
def pB (a:Bool) (c b:H):H:=
 if a=true∧b<c then 1 else 0
def ba{n:H}(a:qZ2 n) (r:Z n->H) (u v:Z n):=
 wa n u v+(if a u v then 1+yh r u v+1 else 1)
private lemma a4{X:Type*}{f:X->X}{x y z:X}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk,Sf,d,c]
lemma pJ{m n:H}(c:qZ2 n) (r:Z n->H) (u v:Z n) (a:H)
  (e:H0) (d:Z (m+4)->H0):
  (next (aC m).step)^[ba c r u v]
   (Y (cfg (.cD .aA) (aa n u v a (St r) (aS c) e d)))=
   Y (cfg .ag (aa n u v (a+pB (c u v) (r u) (r v)) (St r) (aS c) e d)):=by
 change (next (Sc (aj m)))^[ba c r u v] _=_
 have first:=wb c u v a (St r) e d
 have h:=PF n u v a (St r) (aS c) e d (c u v)
 cases hb:c u v with
 | false=>
  rw [hb] at first h
  simp only [SC,if_false] at h
  have g:=a4 (f:=next (Sc (aj m))) first (b:=1) (by simpa only [SO] using h)
  simp [ba,hb,pB] at g ⊢
  exact g
 | true=>
  rw [hb] at first h
  simp only [if_true] at h
  have j:=a4 (f:=next (Sc (aj m))) first (b:=1) (by simpa only [SO] using h)
  have k:=uL r u v a (aS c) e d
  have i:=Gi n u v a (St r) (aS c) e d (compare (r v) (r u))
  have g:=a4 (a4 j k) (b:=1) (by simpa only [SO] using i)
  simp [ba,hb,pB,Tq,SH] at g ⊢
  exact g
lemma D7{n:H}(u v:Z n):wa n u v<=5*n^2+4*n:=by
 have h:=(b5.kU (fun _ _:Z n=>false) u v [] (fun _:Z 0=>[])).steps_le_m
 exact h
lemma d4{n:H}(a:qZ2 n) (r:Z n->H) (u v:Z n):
  ba a r u v<=5*n^2+4*n+8*(al (St r)).length+2:=by
 have c:=D7 u v
 have b:yh r u v<=8*(al (St r)).length:=
  iP.d4 _ _ _
 unfold ba
 split<;>omega
def x9{m n:H}(b:qZ2 n) (r:Z n->H) (u v:Z n) (a:H)
  (d:H0) (c:Z (m+4)->H0):
  Sa (aC m).step
   (cfg (.cD .aA) (aa n u v a (St r) (aS b) d c))
   (Y (cfg .ag (aa n u v (a+pB (b u v) (r u) (r v)) (St r) (aS b) d c)))
   (5*n^2+4*n+8*(al (St r)).length+2) where
 steps:=ba b r u v
 evals_in_steps:=pJ b r u v a d c
 steps_le_m:=d4 b r u v
def Mw{m n:H}(c:qZ2 n) (d:qZ3 n)
  (u v:Z n) (a:H) (e:H0) (b:Z (m+4)->H0):
  Sa (aC m).step
   (cfg (.cD .aA) (aa n u v a (ch.aB d) (aS c) e b))
   (Y (cfg .ag (aa n u v (a+pB (c u v) (d u).val (d v).val)
    (ch.aB d) (aS c) e b))) (13*n^2+4*n+2):=by
 let f:=x9 c (fun x=>(d x).val) u v a e b
 have g:=b0.eC d
 change (al (St (fun x=>(d x).val))).length<=n^2 at g
 refine{f with steps_le_m:=f.steps_le_m.trans ?_}
 omega
end eJ
end
section
namespace dF
open Computability Turing
open a7 (ay aQ af)
open bf (AddPorts cfg cJ)
open cy (bB)
open b3 (next)
open d1 (dA)
open eJ (ah)
open b5 (bb)
open ch (aB fM ja bS gI)
inductive ak where
 | ao | g9 | cH | fD | kI | dL
 | f4 (pc:eJ.ak) | ag
 deriving DecidableEq,Fintype
def ab:eJ.ak->ak
 | .ag=>.dL
 | l=>.f4 l
def k1 (a:Bool):bb:=if a then .row else .cz
def aM (m:H) (a:Bool):AddPorts (ah m) where
 src:=.inl .aD
 dst:=.inl (k1 a)
 tmp:=.inl .cV
 sd:=by cases a<;>simp [k1]
 ts:=by simp
 td:=by cases a<;>simp [k1]
def aj (m:H):ak->ay (ah m) ak
 | .ao=>cJ (aM m true) .ao .g9
 | .g9=>bB (aM m true).tmp (aM m true).src .g9 .cH
 | .cH=>dA (.inl .row) .fD .ag
 | .fD=>cJ (aM m false) .fD .kI
 | .kI=>bB (aM m false).tmp (aM m false).src .kI .dL
 | .dL=>dA (.inl .cz) (.f4 (.cD .aA)) .cH
 | .f4 l=>bW.bd (Sq _) ab (eJ.aj m l)
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inr (eJ.ko m 3)
 Γ _:=aQ
 Λ:=ak
 main:=.ao
 σ:=Bool
 initialState:=false
 m:=aj m
def aa{m n:H}(c:qZ2 n) (e:qZ3 n)
  (d:H0) (b:Z (m+4)->H0) (u v a:H):qZ1 (ah m):=
 eJ.aa n u v a (aB e) (bX.aS c) d b
def eP (f:H->H):H->H
 | 0=>0
 | i+1=>eP f i+f i
lemma MI (f:H->H) (n:H):
  eP f n=((Sx n).map f).sum:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [eP,Tj,ih]
lemma Cw (f : H -> H) (n a : H) (h : ∀ i < n, f i ≤ a) :
  eP f n<=n*a:=by
 induction n with
 | zero=>simp [eP]
 | succ n ih=>
  rw [eP,SF]
  exact SJ (ih (fun i hi=>h i (by omega))) (h n (by omega))
private lemma qZ{A:Type*}(f:A->A) (d g:H->H->A) (h:H->A)
  (c e:H->H) (j:H)
  (k:∀ a,f (d 0 a)=h a)
  (l:∀ i a,f (d (i+1) a)=g i a)
  (m : ∀ i < j, ∀ a, f^[c i] (g i a) = d i (a+e i))
  (b : H) (o : b <= j) (a : H) :
  f^[b+1+eP c b] (d b a)=h (a+eP e b):=by
 induction b generalizing a with
 | zero=>simpa [eP] using k a
 | succ b ih=>
  have n:b+1+1+eP c (b+1)=
    (b+1+eP c b)+(c b+1):=by simp only [eP];omega
  rw [n,Sf,Se f (c b),
   l,m b (by omega),ih (by omega),eP]
  congr 1
  omega
variable{m n:H}(adj:qZ2 n) (π:qZ3 n)
 (out:H0) (base:Z (m+4)->H0)
def iW (u v:H):=
 if gI n (fM adj) u v=true∧bS (aB π) v<bS (aB π) u then 1 else 0
def n4 (u v:H):H:=
 if hu:u<n then if hv:v<n then
  eJ.ba adj (fun i=>(π i).val) ⟨u,hu⟩ ⟨v,hv⟩ else 0 else 0
def od (u:H):=(2*n+2)+(n+1+eP (n4 adj π u) n)
def c5:=(2*n+2)+(n+1+eP (od adj π) n)
def dH (n:H):=13*n^4+4*n^3+5*n^2+6*n+3
lemma PQ:
  eP (fun u=>eP (iW adj π u) n) n=
   Sw adj π:=by
 rw [<-ch.xU adj π]
 simp only [MI,ja]
 rfl
private lemma pJ (u v:Z n) (a:H):
  (next (Sc (aj m)))^[n4 adj π u v]
   (Y (cfg (.f4 (.cD .aA)) (aa adj π out base u v a)))=
   Y (cfg .dL (aa adj π out base u v (a+iW adj π u v))):=by
 have g (l:eJ.ak) (h:l≠.ag):aj m (ab l)=
   bW.bd (Sq _) ab (eJ.aj m l):=by
  cases l<;>first | rfl | contradiction
 let b:=fun i:Z n=>(π i).val
 let c:=cfg (eJ.ak.cD .aA) (aa adj π out base u v a)
 let f:=cfg eJ.ak.ag (aa adj π out base u v
  (a+eJ.pB (adj u v) (π u).val (π v).val))
 let d:Sa (Sc (eJ.aj m))
   c (Y f) (eJ.ba adj b u v):=
  ⟨⟨_,eJ.pJ adj b u v a out base⟩,le_rfl⟩
 let e:=bW.eY (Sq (ah m)) ab
  (eJ.aj m) (aj m) .ag rfl g c f rfl d
 simp only [n4,dif_pos u.isLt,dif_pos v.isLt,iW,
  ch.nt,ch.se]
 exact e.evals_in_steps
lemma CS (u v a:H):
  d1.aq (.inl bb.row) (aa adj π out base 0 v) u a=
   aa adj π out base u v a:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma Aa (u v a:H):
  d1.aq (.inl bb.cz) (aa adj π out base u 0) v a=
   aa adj π out base u v a:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma GE (a:H):
  (next (Sc (aj m)))^[2*n+2] (Y (cfg .ao (aa adj π out base 0 0 a)))=
   Y (cfg .cH (aa adj π out base n 0 a)):=by
 have b (v:H):(aM m true).aq (aa adj π out base 0 0 a) (af n) (af v) []=
   aa adj π out base v 0 a:=by
  funext k
  rcases k with s | i
  · cases s<;>rfl
  · rfl
 have h:=bf.ke (aj m) (aM m true) .ao .g9 .cH
  rfl rfl (aa adj π out base 0 0 a) n 0
 rwa [Si,b,b] at h
lemma Gy (u a:H):
  (next (Sc (aj m)))^[2*n+2] (Y (cfg .fD (aa adj π out base u 0 a)))=
   Y (cfg .dL (aa adj π out base u n a)):=by
 have b (v:H):(aM m false).aq (aa adj π out base u 0 a) (af n) (af v) []=
   aa adj π out base u v a:=by
  funext k
  rcases k with s | i
  · cases s<;>rfl
  · rfl
 have h:=bf.ke (aj m) (aM m false) .fD .kI .dL
  rfl rfl (aa adj π out base u 0 a) n 0
 rwa [Si,b,b] at h
lemma Ks (u:Z n) (a:H):
  (next (Sc (aj m)))^[n+1+eP (n4 adj π u) n]
   (Y (cfg .dL (aa adj π out base u n a)))=
   Y (cfg .cH (aa adj π out base u 0 (a+eP (iW adj π u) n))):=by
  apply qZ (next (Sc (aj m)))
    (fun v a => Y (cfg .dL (aa adj π out base u v a)))
    (fun v a => Y (cfg (.f4 (.cD .aA)) (aa adj π out base u v a)))
    (fun a => Y (cfg .cH (aa adj π out base u 0 a))) _ _ n _ _ _ _ le_rfl
  · intro a
    simpa only [next, Tn, Aa adj π out base] using
      d1.os (aj m) (.inl bb.cz) .dL (.f4 (.cD .aA))
        .cH rfl (aa adj π out base u 0) a
  · intro v a
    simpa only [next, Tn, Aa adj π out base] using
      d1.ma (aj m) (.inl bb.cz) .dL (.f4 (.cD .aA))
        .cH rfl (aa adj π out base u 0) v a
  · intro v hv a
    exact pJ adj π out base u ⟨v,hv⟩ a
private lemma yv (u:Z n) (a:H):
  (next (Sc (aj m)))^[od adj π u]
   (Y (cfg .fD (aa adj π out base u 0 a)))=
   Y (cfg .cH (aa adj π out base u 0 (a+eP (iW adj π u) n))):=by
 rw [od,Sk (2*n+2) (n+1+eP (n4 adj π u) n),
  Sf,Gy,Ks]
lemma L7 (a:H):
  (next (Sc (aj m)))^[n+1+eP (od adj π) n]
   (Y (cfg .cH (aa adj π out base n 0 a)))=
   Y (cfg .ag (aa adj π out base 0 0
        (a+eP (fun u => eP (iW adj π u) n) n))) := by
  apply qZ (next (Sc (aj m)))
    (fun u a => Y (cfg .cH (aa adj π out base u 0 a)))
    (fun u a => Y (cfg .fD (aa adj π out base u 0 a)))
    (fun a => Y (cfg .ag (aa adj π out base 0 0 a))) _ _ n _ _ _ _ le_rfl
  · intro a
    simpa only [next, Tn, CS adj π out base] using
      d1.os (aj m) (.inl bb.row) .cH .fD .ag rfl
        (fun a => aa adj π out base 0 0 a) a
  · intro u a
    simpa only [next, Tn, CS adj π out base] using
      d1.ma (aj m) (.inl bb.row) .cH .fD .ag rfl
        (fun a => aa adj π out base 0 0 a) u a
  · intro u hu a
    exact yv adj π out base ⟨u,hu⟩ a
lemma GK (a:H):
  (next (aC m).step)^[c5 adj π] (Y (cfg ak.ao (aa adj π out base 0 0 a)))=
   Y (cfg ak.ag (aa adj π out base 0 0
    (a+Sw adj π))):=by
 change (next (Sc (aj m)))^[c5 adj π]
  (Y (cfg ak.ao (aa adj π out base 0 0 a)))=
  Y (cfg ak.ag (aa adj π out base 0 0
   (a+Sw adj π)))
 rw [c5,Sk (2*n+2) (n+1+eP (od adj π) n),Sf,
  GE,L7,PQ]
lemma h8:c5 adj π<=dH n:=by
 let P:=13*n^2+4*n+2
 have b (u v:H) (hu:u<n) (hv:v<n):n4 adj π u v<=P:=by
  simp only [n4,dif_pos hu,dif_pos hv]
  exact (eJ.Mw adj π ⟨u,hu⟩ ⟨v,hv⟩ 0 []
   (fun _:Z (0+4)=>[])).steps_le_m
 let R:=(2*n+2)+(n+1+n*P)
 have a (u:H) (hu:u<n):od adj π u<=R:=by
  exact SU (SU (Cw _ n P (fun v hv=>b u v hu hv)) _) _
 have h:=Cw (od adj π) n R a
 calc
  c5 adj π<=(2*n+2)+(n+1+n*R):=SU (SU h _) _
  _=dH n:=by dsimp [R,P,dH];ring
def wT (a:H):
  Sa (aC m).step (cfg ak.ao (aa adj π out base 0 0 a))
   (Y (cfg ak.ag (aa adj π out base 0 0
    (a+Sw adj π)))) (dH n):=
 ⟨⟨_,GK adj π out base a⟩,h8 adj π⟩
def z0{K L:Type}[DecidableEq K]
  (p:ah m ≃ K) (M:L->ay K L) (b:ak->L)
  (c:∀ pc,pc≠.ag->M (b pc)=bW.bd p b (aj m pc))
  (a:H):
  Sa (Sc M)
   (cfg (b .ao) ((aa adj π out base 0 0 a)∘p.symm))
   (Y (cfg (b .ag) ((aa adj π out base 0 0
    (a+Sw adj π))∘p.symm))) (dH n):=
 bW.eY p b (aj m) M .ag rfl c _ _ rfl
  (wT adj π out base a)
end dF
end
section
namespace e5
open Computability Turing
open a7 (ay aQ af)
open bf (AddPorts cfg)
open d3 (eT eW)
open a9 (bR)
open bJ (al)
open ch (aB)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev ah:=Z 20
abbrev vJ:=kQ.ak
abbrev vU:=dF.ak
def pQ:kQ.ah 12 ≃ ah where
 toFun
  | .inl .cY=>14
  | .inl .a8=>15
  | .inl .old=>9
  | .inl .pos=>10
  | .inl .src=>12
  | .inl .rev=>0
  | .inl .out=>8
  | .inl .tmp=>2
  | .inr i=>![1,3,4,5,6,7,11,13,16,17,18,19] i
 invFun:=![.inl .rev,.inr 0,.inl .tmp,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inl .out,.inl .old,.inl .pos,.inr 6,.inl .src,.inr 7,.inl .cY,.inl .a8,.inr 8,.inr 9,.inr 10,.inr 11]
 left_inv:=by decide
 right_inv:=by decide
def iI:eJ.ah 8 ≃ ah where
 toFun
  | .inl .cD=>0
  | .inl .bm=>1
  | .inl .cV=>2
  | .inl .aO=>3
  | .inl .aD=>4
  | .inl .row=>5
  | .inl .cz=>6
  | .inl .kG=>7
  | .inr i=>![8,9,10,11,12,13,14,15,16,17,18,19] i
 invFun:=![.inl .cD,.inl .bm,.inl .cV,.inl .aO,.inl .aD,.inl .row,.inl .cz,.inl .kG,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,.inr 7,.inr 8,.inr 9,.inr 10,.inr 11]
 left_inv:=by decide
 right_inv:=by decide
inductive aN where
 | gen (l:vJ) | bq (l:vU) | compare | aR (o:Ordering)
 | g1 (o:Ordering) | f0
 deriving DecidableEq,Fintype
def tY (a:aN->Λ):vJ->Λ
 | .ag=>a (.bq .ao)
 | l=>a (.gen l)
def lq (a:aN->Λ):vU->Λ
 | .ag=>a .compare
 | l=>a (.bq l)
def kY:AddPorts ah:=⟨11,13,2,by decide,by decide,by decide⟩
def ax (a:aN->Λ) (b c:Λ):aN->ay ah Λ
 | .gen l=>bW.bd pQ (tY a) (kQ.ax 12 id l)
 | .bq l=>bW.bd iI (lq a) (dF.aj 8 l)
 | .compare=>eT kY (a .compare) (fun o=>a (.aR o))
 | .aR o=>eW kY (a (.aR o)) (a (.g1 o))
 | .g1 o=>bR 11 (a (.g1 o)) (if o=.lt then b else a .f0)
 | .f0=>bR 8 (a .f0) c
def aa (n:H) (b f d:H0) (c u k e:H)
  (a:qZ1 (Z 4)):qZ1 ah:=
 ![[],b,[],[],af n,[],[],[],d,[],[],af e,f,af c,
  af u,af k,a 0,a 1,a 2,a 3]
def bj{X:Type*}{f:X->Option X}{x y:X}{z:Option X}{a b:H}
  (h:Sa f x (Y y) a)
  (h':Sa f y z b):Sa f x z (a+b):=by
 simpa only [Sk b a] using Sp f a b x y z h h'
def b9{X:Type*}{f:X->Option X}{x:X}{y:Option X}{a b:H}
  (h:Sa f x y a) (c:a<=b):Sa f x y b:=
 {h with steps_le_m:=h.steps_le_m.trans c}
def A7 (n:H) (b:H0) (c s:H) (a:qZ1 (Z 4)):
  qZ1 (Z 12):=
 ![b,[],af n,[],[],[],af s,af c,a 0,a 1,a 2,a 3]
lemma IA (n:H) (b d e:H0) (c u k s:H)
  (a:qZ1 (Z 4)):
  (kQ.aa (af u) (af k) (af 0) (af 0) d [] e
   (A7 n b c s a))∘pQ.symm=aa n b d e c u k s a:=by
 funext j
 fin_cases j<;>rfl
private def uX (b:H0) (c u k:H) (a:qZ1 (Z 4)):
  qZ1 (Z 12):=
 ![[],[],[],[],b,af c,af u,af k,a 0,a 1,a 2,a 3]
lemma On{n:H}(a:qZ2 n) (d:qZ3 n)
  (e:H0) (c u k s:H) (b:qZ1 (Z 4)):
  (dF.aa a d [] (uX e c u k b) 0 0 s)∘iI.symm=
   aa n (bX.aS a) e (al (aB d)) c u k s b:=by
 funext j
 fin_cases j<;>rfl
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:aN->Λ) (yes no:Λ)
 (ok:∀ s,M (ab s)=ax ab yes no s)
include ok in
private def xk{n:H}(b:qZ3 n) (u k:Z n) (e:H0)
  (f:H) (d:qZ1 (Z 4)):Sa (Sc M)
  (cfg (ab (.gen .a6)) (aa n e (al (aB b)) [] f u k 0 d))
  (Y (cfg (ab (.bq .ao)) (aa n e (al (aB b)) (al (aB (bV.er b u k)))
   f u k 0 d))) (11*n^2+10*n+3):=by
 let c:=A7 n e f 0 d
 have g (l:vJ) (hl:l≠.ag):M (tY ab l)=
   bW.bd pQ (tY ab) (kQ.ax 12 id l):=by
  cases l<;>first | exact ok _ | contradiction
 have a:=bW.eY pQ (tY ab) (kQ.ax 12 id)
  M .ag rfl g _ _ rfl (kQ.Lm b u k [] c)
 change Sa (Sc M)
  (cfg (ab (.gen .a6)) ((kQ.aa (af u) (af k) (af 0) (af 0)
   (al (aB b)) [] [] c)∘pQ.symm))
  (Y (cfg (ab (.bq .ao)) ((kQ.aa (af u) (af k) (af 0) (af 0)
   (al (aB b)) [] (al (aB (bV.er b u k))++[]) c)∘pQ.symm)))
  (11*n^2+10*n+3) at a
 simpa only [Sj,c,IA] using a
include ok in
private def pU{n:H}(a:qZ2 n) (b:qZ3 n) (e:H0)
  (d u k:H) (c:qZ1 (Z 4)):Sa (Sc M)
  (cfg (ab (.bq .ao)) (aa n (bX.aS a) e (al (aB b)) d u k 0 c))
  (Y (cfg (ab .compare) (aa n (bX.aS a) e (al (aB b))
   d u k (cost a b) c))) (dF.dH n):=by
 have f (l:vU) (hl:l≠.ag):M (lq ab l)=
   bW.bd iI (lq ab) (dF.aj 8 l):=by
  cases l<;>first | exact ok _ | contradiction
 simpa only [On,lq,Si] using dF.z0 a b []
  (uX e d u k c) iI M (lq ab) f 0
lemma OD (n:H) (b d e:H0) (c u k s:H) (a:qZ1 (Z 4)):
  Sb (aa n b d e c u k s a) 11 []=aa n b d e c u k 0 a:=by
 funext j
 fin_cases j<;>rfl
lemma OB (n:H) (b d e:H0) (c u k s:H) (a:qZ1 (Z 4)):
  Sb (aa n b d e c u k s a) 8 []=aa n b d [] c u k s a:=by
 funext j
 fin_cases j<;>rfl
def iQ (n:H):=dF.dH n+15*n^2+10*n+7
include ok in
def EE{n:H}(e:qZ2 n) (m:qZ3 n) (u k:Z n) (d:H)
  (f:qZ1 (Z 4)):
  let j:=al (aB m)
  let i:=bV.er m u k
  let b:=bX.aS e
  Sa (Sc M) (cfg (ab (.gen .a6)) (aa n b j [] d u k 0 f))
      (if cost e i < d then
        Y (cfg yes (aa n b j (al (aB i)) d u k 0 f))
       else Y (cfg no (aa n b j [] d u k 0 f))) (iQ n) := by
  let j := al (aB m)
  let i := bV.er m u k
  let a := cost e i
  let p := al (aB i)
  let b := bX.aS e
  let o := compare a d
  let c := fun (v : H) => aa n b j p d u k v f
  have g := xk M ab yes no ok m u k b d f
  have z := pU M ab yes no ok e i j d u k f
  have A := d3.g2 M kY (ab .compare)
    (fun o => ab (.aR o)) (fun o => ab (.g1 o)) (ok .compare) (fun o => ok (.aR o))
    (c a) a d rfl rfl rfl
  let r : Sa (Sc M) (cfg (ab .compare) (c a))
      (Y (cfg (ab (.g1 o)) (c a))) (2*min a d+2) := ⟨⟨_,A⟩,le_rfl⟩
  have s := a9.da M 11 (ab (.g1 o))
    (if o=.lt then yes else ab .f0) (ok (.g1 o)) (c a)
  change (b3.next (Sc M))^[(af a).length+1] (Y (cfg _ (c a))) =
    Y (cfg _ (Sb (c a) 11 [])) at s
  have x : Sb (c a) 11 [] = c 0 := OD ..
  rw [x,show (af a).length = a by simp [af]] at s
  let l : Sa (Sc M) (cfg (ab (.g1 o)) (c a))
      (Y (cfg (if o=.lt then yes else ab .f0) (c 0))) (a+1) := ⟨⟨_,s⟩,le_rfl⟩
  have w := bj (bj (bj g z) r) l
  have B : a <= n^2 := by simpa only [pow_two] using bV.lL e i
  have C : p.length <= n^2 := b0.eC i
  change Sa _ _ (if a < d then Y (cfg yes (c 0)) else _) _
  by_cases h : a < d
  · have t : o=.lt := by simp [o,Sy,h]
    rw [if_pos h]
    simpa only [if_pos t] using b9 w (by unfold iQ; omega : _ <= iQ n)
  · have t : o≠.lt := by simp only [o, Sy, if_neg h]; split <;> decide
    rw [if_neg h]
    have q := a9.da M 8 (ab .f0) no (ok .f0) (c 0)
    change (b3.next (Sc M))^[p.length+1] (Y (cfg _ (c 0))) =
      Y (cfg _ (Sb (c 0) 8 [])) at q
    rw [show Sb (c 0) 8 [] = aa n b j [] d u k 0 f from OB ..] at q
    let y : Sa (Sc M) (cfg (ab .f0) (c 0))
        (Y (cfg no (aa n b j [] d u k 0 f))) (p.length+1) :=
      ⟨⟨_,q⟩,le_rfl⟩
    rw [if_neg t] at w
    exact b9 (bj w y) (by unfold iQ; omega)
end e5
end
section
namespace kO
open Computability Turing
open a7 (ay aQ aL af an)
open bf (cfg AddPorts)
open e5 (ah aN aa bj b9 iQ)
open d3 (eT eW)
open a9 (bR)
open ck (dB dW)
open bJ (al)
open ch (aB ja fM)
open dI (er gN)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
inductive ak where
 | aK (cH:Bool) | aR (cH:Bool) (o:Ordering) | bn (s:aN)
 | lH | dx | oV | kX (won:Bool) | o0 (won:Bool)
 | aA | c4 | ag (won:Bool)
 deriving DecidableEq,Fintype
def vi (a:Bool):AddPorts ah:=
 ⟨if a then 14 else 15,4,2,by cases a<;>decide,by cases a<;>decide,by decide⟩
def bY:AddPorts ah:=⟨12,8,2,by decide,by decide,by decide⟩
def hN:Bool->Ordering->ak
 | true,.lt=>.aK false
 | true,_=>.kX false
 | false,.lt=>.bn (.gen .a6)
 | false,_=>.dx
def ax (a:ak->Λ):ak->ay ah Λ
 | .aK s=>eT (vi s) (a (.aK s)) (fun o=>a (.aR s o))
 | .aR s o=>eW (vi s) (a (.aR s o)) (a (hN s o))
 | .bn s=>e5.ax (fun j=>a (.bn j)) (a (.kX true)) (a .lH) s
 | .lH=>.push 15 (fun _=>aL) (an (a (.aK false)))
 | .dx=>bR 15 (a .dx) (a .oV)
 | .oV=>.push 14 (fun _=>aL) (an (a (.aK true)))
 | .kX won=>bR 14 (a (.kX won)) (a (.o0 won))
 | .o0 won=>bR 15 (a (.o0 won)) (a (if won then .ag true else .aA))
 | .aA=>dB bY (a .aA) (a .c4)
 | .c4=>dW bY (a .c4) (a (.ag false))
 | .ag _=>.halt
def cI (M:Λ->ay ah Λ) (a:ak->Λ):=
 ∀ l,(∀ b,l≠.ag b)->M (a l)=ax a l
def row (b:qZ5) (u k a:H):=
 (Vb k a).map (er b u)
def oe (b:qZ5) (n u a:H):=
 (Vb u a).flatMap (fun j=>row b j 0 n)
lemma Od (n:H) (a:qZ5):
  oe a n 0 n=dI.fW n a:=by
 have b (us ds:qZ5):
   us.flatMap (fun j=>ds.map (er a j))=
    (us×ˢ ds).map (fun f4=>er a f4.1 f4.2):=by
  induction us with
  | nil=>rfl
  | cons u us ih=>simp [List.product_cons,ih,Td,SI]
 simpa only [dI.fW,oe,row,List.range_eq_range'] using
  b (Sx n) (Sx n)
def l7{n:H}(a:qZ2 n) (c:qZ3 n) (b:List (qZ5)):=
 b.find? (fun xs=>decide (ja n (fM a) xs<cost a c))
def a5{n:H}(a:qZ2 n) (b:qZ3 n)
  (d:qZ1 (Z 4)) (u k:H) (c:H0):=
 aa n (bX.aS a) (al (aB b)) c (cost a b) u k 0 d
def aO{n:H}(b:qZ2 n) (c:qZ3 n) (d:ak->Λ)
  (e:qZ1 (Z 4)) (a:Option (qZ5)):=
 Y (cfg (d (.ag a.isSome)) (a5 b c e 0 0 (al (a.getD (aB c)))))
def ki (n:H):=2*n^2+2*n+4
def p3 (n:H):=2*n+2
def rA (n:H):=p3 n+iQ n+1
def uV (n:H):=p3 n+(n+1)+1
def yt (n:H):=p3 n+(n*rA n+uV n)
def lh (n a:H):=a*yt n+(p3 n+ki n)
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:ak->Λ) (ok:cI M ab)
 {n:H}(adj:qZ2 n) (π:qZ3 n) (ai:qZ1 (Z 4))
private lemma sG (u k v:H) (c:H0):
  Sb (a5 adj π ai u k c) 14 (af v)=a5 adj π ai v k c:=by
 funext j
 fin_cases j<;>rfl
lemma yE (u k v:H) (c:H0):
  Sb (a5 adj π ai u k c) 15 (af v)=a5 adj π ai u v c:=by
 funext j
 fin_cases j<;>rfl
lemma Gv (u k:H) (c:H0):
  bY.aq (a5 adj π ai u k []) (al (aB π)) c []=a5 adj π ai u k c:=by
 funext j
 fin_cases j<;>rfl
include ok in
def vj (a:Bool) (u k:H):
  Sa (Sc M) (cfg (ab (.aK a)) (a5 adj π ai u k []))
   (Y (cfg (ab (hN a (compare (if a then u else k) n))) (a5 adj π ai u k [])))
   (p3 n):=by
 have src:(a5 adj π ai u k []) (vi a).src=af (if a then u else k):=by cases a<;>rfl
 have h:=d3.g2 M (vi a) (ab (.aK a))
  (fun o=>ab (.aR a o)) (fun o=>ab (hN a o)) (ok (.aK a) (by simp))
  (fun o=>ok (.aR a o) (by simp)) (a5 adj π ai u k []) _ n src rfl rfl
 exact⟨⟨_,h⟩,by change 2*min (if a then u else k) n+2<=2*n+2;omega⟩
include ok in
def lH (u k:H):Sa (Sc M)
  (cfg (ab .lH) (a5 adj π ai u k []))
  (Y (cfg (ab (.aK false)) (a5 adj π ai u (k+1) []))) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Y (Sd (M (ab .lH)) false (a5 adj π ai u k []))=_
 rw [ok .lH (by simp)]
 change Y (cfg (ab (.aK false)) (Sb (a5 adj π ai u k []) 15 (af (k+1))))=_
 rw [yE]
include ok in
def N5 (u:H):Sa (Sc M)
  (cfg (ab .dx) (a5 adj π ai u n []))
  (Y (cfg (ab (.aK true)) (a5 adj π ai (u+1) 0 []))) ((n+1)+1):=by
 have h:=a9.da M 15 (ab .dx) (ab .oV)
  (ok .dx (by simp)) (a5 adj π ai u n [])
 change (b3.next (Sc M))^[(af n).length+1]
  (Y (cfg (ab .dx) (a5 adj π ai u n [])))=
  Y (cfg (ab .oV) (Sb (a5 adj π ai u n []) 15 (af 0))) at h
 rw [yE,show (af n).length=n by simp [af]] at h
 let a:Sa (Sc M) _ _ (n+1):=⟨⟨_,h⟩,le_rfl⟩
 apply bj a
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Y (Sd (M (ab .oV)) false (a5 adj π ai u 0 []))=_
 rw [ok .oV (by simp)]
 change Y (cfg (ab (.aK true)) (Sb (a5 adj π ai u 0 []) 14 (af (u+1))))=_
 rw [sG]
include ok in
private def hQ (a:Bool) (u k:H) (l:u<=n) (j:k<=n) (e:qZ5):
  Sa (Sc M)
   (cfg (ab (.kX a)) (a5 adj π ai u k (if a then al e else [])))
   (aO adj π ab ai (if a then Y e else none)) (ki n):=by
 let w:=if a then al e else []
 have d:=a9.da M 14 (ab (.kX a)) (ab (.o0 a))
  (ok (.kX a) (by simp)) (a5 adj π ai u k w)
 change (b3.next (Sc M))^[(af u).length+1] (Y (cfg _ (a5 adj π ai u k w)))=
  Y (cfg _ (Sb (a5 adj π ai u k w) 14 (af 0))) at d
 rw [sG,show (af u).length=u by simp [af]] at d
 have b:=a9.da M 15 (ab (.o0 a)) (ab (if a then .ag true else .aA))
  (ok (.o0 a) (by simp)) (a5 adj π ai 0 k w)
 change (b3.next (Sc M))^[(af k).length+1] (Y (cfg _ (a5 adj π ai 0 k w)))=
  Y (cfg _ (Sb (a5 adj π ai 0 k w) 15 (af 0))) at b
 rw [yE,show (af k).length=k by simp [af]] at b
 let h:Sa (Sc M) _ _ (u+1):=⟨⟨_,d⟩,le_rfl⟩
 let i:Sa (Sc M) _ _ (k+1):=⟨⟨_,b⟩,le_rfl⟩
 have f:=bj h i
 cases a with
 | true=>
  exact b9 f (by unfold ki;omega)
 | false=>
  have c:=ck.eI M bY (ab .aA) (ab .c4) (ab (.ag false))
   (ok .aA (by simp)) (ok .c4 (by simp)) (a5 adj π ai 0 0 []) (al (aB π)) []
  simp only [Gv,Sj] at c
  let g:Sa (Sc M) _ _ (2*(al (aB π)).length+2):=
   ⟨⟨_,c⟩,le_rfl⟩
  exact b9 (bj f g) (by have:=b0.eC π;unfold ki;omega)
include ok in
def FH (u k:Z n):
  let c:=er (aB π) u k
  Sa (Sc M) (cfg (ab (.bn (.gen .a6))) (a5 adj π ai u k []))
   (if ja n (fM adj) c<cost adj π then
     Y (cfg (ab (.kX true)) (a5 adj π ai u k (al c)))
    else Y (cfg (ab .lH) (a5 adj π ai u k []))) (iQ n):=by
 have h:=e5.EE M (fun j=>ab (.bn j))
  (ab (.kX true)) (ab .lH) (fun j=>ok (.bn j) (by simp)) adj π u k (cost adj π) ai
 dsimp only
 rw [dI.ym,ch.xU]
 exact h
include ok in
def Kq (u:Z n) (b:List (qZ5)) (B:H) (p:ki n<=B)
  (i:Sa (Sc M)
   (cfg (ab (.aK true)) (a5 adj π ai (u.val+1) 0 [])) (aO adj π ab ai (l7 adj π b)) B)
  (a k:H) (q:k+a=n):
  Sa (Sc M) (cfg (ab (.aK false)) (a5 adj π ai u k []))
      (aO adj π ab ai (l7 adj π (row (aB π) u k a ++ b)))
      (a*rA n+uV n+B) := by
  induction a generalizing k with
  | zero =>
    have l : k=n := by omega
    subst k
    have t := vj M ab ok adj π ai false u n
    have h : hN false (compare n n) = .dx := by simp [hN]
    change Sa _ _ (Y (cfg (ab (hN false (compare n n))) _)) _ at t
    rw [h] at t
    have m := bj (bj t (N5 M ab ok adj π ai u)) i
    simpa only [UI,Si,row,List.range'_zero,Vk,UA,uV,SH] using m
  | succ a ih =>
    have g : k<n := by omega
    let v : Z n := ⟨k,g⟩
    let c := er (aB π) u k
    have t := vj M ab ok adj π ai false u k
    have h : hN false (compare k n) = .bn (.gen .a6) := by simp [hN,Sy,g]
    change Sa _ _ (Y (cfg (ab (hN false (compare k n))) _)) _ at t
    rw [h] at t
    have f := FH M ab ok adj π ai u v
    change Sa _ _ (if ja n (fM adj) c < cost adj π then _ else _) _ at f
    have split : row (aB π) u k (a+1) ++ b = c :: (row (aB π) u (k+1) a ++ b) := by
      simp [row,c,Vf]
    rw [split]
    by_cases d : ja n (fM adj) c < cost adj π
    · rw [if_pos d] at f
      have e : l7 adj π (c :: (row (aB π) u (k+1) a ++ b))= Y c := by simp [l7,d]
      rw [e]
      have o := hQ M ab ok adj π ai true u k u.isLt.le g.le c
      exact b9 (bj (bj t f) o) (by
        rw [SF]; unfold rA; omega)
    · rw [if_neg d] at f
      have e : l7 adj π (c :: (row (aB π) u (k+1) a ++ b)) =
          l7 adj π (row (aB π) u (k+1) a ++ b) := by simp [l7,d]
      rw [e]
      have j := ih (k+1) (by omega)
      exact b9 (bj (bj (bj t f) (lH M ab ok adj π ai u k)) j)
        (by rw [SF]; unfold rA; omega)
include ok in
def L6 (a u:H) (h:u+a=n):
  Sa (Sc M) (cfg (ab (.aK true)) (a5 adj π ai u 0 []))
   (aO adj π ab ai (l7 adj π (oe (aB π) n u a))) (lh n a):=by
 induction a generalizing u with
 | zero=>
  have f:u=n:=by omega
  subst u
  have t:=vj M ab ok adj π ai true n 0
  have b:hN true (compare n n)=.kX false:=by simp [hN]
  change Sa _ _ (Y (cfg (ab (hN true (compare n n))) _)) _ at t
  rw [b] at t
  exact b9 (bj t (hQ M ab ok adj π ai false n 0 le_rfl (TX _) []))
   (by simp [lh])
 | succ a ih=>
  have c:u<n:=by omega
  let v:Z n:=⟨u,c⟩
  have t:=vj M ab ok adj π ai true u 0
  have b:hN true (compare u n)=.aK false:=by simp [hN,Sy,c]
  change Sa _ _ (Y (cfg (ab (hN true (compare u n))) _)) _ at t
  rw [b] at t
  have e:=ih (u+1) (by omega)
  have d:=Kq M ab ok adj π ai v (oe (aB π) n (u+1) a) (lh n a)
   (by unfold lh;omega) e n 0 (Si _)
  have g:oe (aB π) n u (a+1)=row (aB π) u 0 n++oe (aB π) n (u+1) a:=by
   simp [oe,Vf]
  rw [g]
  exact b9 (bj t d) (by unfold lh yt;rw [SF];omega)
include ok in
def Ik:Sa (Sc M)
  (cfg (ab (.aK true)) (a5 adj π ai 0 0 []))
  (aO adj π ab ai (gN n (fM adj) (aB π))) (lh n n):=by
 have h:=L6 M ab ok adj π ai n 0 (Si _)
 rw [Od] at h
 simpa only [l7,gN,ch.xU] using h
lemma MB (n:H):
  lh n n=13*n^6+4*n^5+20*n^4+18*n^3+20*n^2+10*n+6:=by
 unfold lh yt rA uV p3 ki iQ dF.dH
 ring
end kO
end
section
namespace iO
open Computability Turing
open a7 (ay aQ af aL an)
open bf (AddPorts c1 cfg cJ ig)
open e5 (ah bj b9)
open a9 (bR)
open bJ (al)
open ch (aB fM)
open cy (bB)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev vV:=dF.ak
abbrev zj:=kO.ak
inductive ak where
 | ep | qU | ie | gO | fC | gP | q6
 | bq (l:vV) | aK | aF (l:zj)
 | pg | fA | rD
 | i1 (NL:Bool) | q7 (NL:Bool) | q5 | ag
 deriving DecidableEq,Fintype
def Af:AddPorts ah:=⟨4,17,2,by decide,by decide,by decide⟩
def ek:c1 ah where
 src:=4
 dst:=16
 tmp:=2
 ee:=17
 aU:=7
 sd:=by decide
 ts:=by decide
 td:=by decide
 l8:=by decide
 js:=by decide
 jm:=by decide
def xQ:AddPorts ah:=⟨8,12,2,by decide,by decide,by decide⟩
def iI:eJ.ah 8 ≃ ah:=
 (e5.iI.trans (Equiv.swap 8 12)).trans (Equiv.swap 11 13)
def lq (a:ak->Λ):vV->Λ
 | .ag=>a .aK
 | l=>a (.bq l)
def uW (a:ak->Λ):zj->Λ
 | .ag true=>a .pg
 | .ag false=>a (.i1 false)
 | l=>a (.aF l)
def ax (a:ak->Λ):ak->ay ah Λ
 | .ep=>cJ Af (a .ep) (a .qU)
 | .qU=>bB 2 4 (a .qU) (a .ie)
 | .ie=>ig ek (a .gO) (a .gP)
 | .gO=>cJ ek.toAddPorts (a .gO) (a .fC)
 | .fC=>bB 2 4 (a .fC) (a .ie)
 | .gP=>bB 7 17 (a .gP) (a .q6)
 | .q6=>bR 17 (a .q6) (a (.bq .ao))
 | .bq l=>bW.bd iI (lq a) (dF.aj 8 l)
 | .aK=>.pop 16 (fun _ w=>w.isSome) (.branch id
  (an (a (.aF (.aK true)))) (an (a (.i1 false))))
 | .aF l=>kO.ax (uW a) l
 | .pg=>bR 12 (a .pg) (a .fA)
 | .fA=>ck.dB xQ (a .fA) (a .rD)
 | .rD=>ck.dW xQ (a .rD) (a (.i1 true))
 | .i1 s=>bR 8 (a (.i1 s)) (a (.q7 s))
 | .q7 s=>bR 13 (a (.q7 s))
  (a (if s then .bq .ao else .q5))
 | .q5=>bR 16 (a .q5) (a .ag)
 | .ag=>.halt
def cI (M:Λ->ay ah Λ) (a:ak->Λ):=
 ∀ l,l≠.ag->M (a l)=ax a l
def AT (c b:H) (a:qZ1 (Z 2)):qZ1 (Z 4):=
 ![af c,af b,a 0,a 1]
def aa{n:H}(b:qZ2 n) (f g:H0) (a d e:H)
  (c:qZ1 (Z 2)):qZ1 ah:=
 e5.aa n (bX.aS b) f g a 0 0 0
  (AT d e c)
def FY (M:Λ->ay ah Λ) (p:ah) (a cq:Λ) (h:M a=bR p a cq)
  (b:qZ1 ah):Sa (Sc M) (cfg a b)
   (Y (cfg cq (Sb b p []))) ((b p).length+1):=
 ⟨⟨_,a9.da M p a cq h b⟩,le_rfl⟩
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:ak->Λ) (ok:cI M ab)
 {n:H}(adj:qZ2 n) (bg:qZ1 (Z 2))
abbrev oE{L:Type}(M:L->ay ah L) (p q:L) (x y:qZ1 ah) (t:H):=
 Sa (Sc M) (cfg p x) (Y (cfg q y)) t
def tf{L:Type}{M:L->ay ah L}{p q x y u v t}
 (a:oE M p q x y t)
 (b:x=u:=by funext j;fin_cases j<;>rfl)
 (c:y=v:=by funext j;fin_cases j<;>rfl):oE M p q u v t:=b ▸ c ▸ a
private def erase (p q:ak) (k:ah) (x y:qZ1 ah) (t:H)
  (a:ax ab p=bR k (ab p) (ab q):=by rfl)
  (b:p≠.ag:=by simp)
  (d:Sb x k []=y:=by funext j;fin_cases j<;>rfl)
  (c:(x k).length+1=t:=by first | rfl | change (af _).length+1=_;simp [af]):
  oE M (ab p) (ab q) x y t:=
 c ▸ d ▸ FY M k _ _ ((ok p b).trans a) x
def AD (b:Bool) (r c:H0) (a f:H):
  oE M (ab (.i1 b)) (ab (if b then .bq .ao else .q5))
   (aa adj r c a f 0 bg) (aa adj r [] 0 f 0 bg) ((c.length+1)+(a+1)):=
 bj (erase M ab ok (.i1 b) (.q7 b) 8 _ (aa adj r [] a f 0 bg) _)
  (erase M ab ok (.q7 b) _ 13 _ _ _)
private def uX (f:H) (a:qZ1 (Z 2)):qZ1 (Z 12):=
 ![[],[],[],[],[],[],[],[],af f,[],a 0,a 1]
include ok in
private def pU (a:qZ3 n) (f:H):
  Sa (Sc M) (cfg (ab (.bq .ao)) (aa adj (al (aB a)) [] 0 f 0 bg))
   (Y (cfg (ab .aK) (aa adj (al (aB a)) [] (cost adj a) f 0 bg)))
   (dF.dH n):=by
 have b (l:vV) (hl:l≠.ag):M (lq ab l)=
   bW.bd iI (lq ab) (dF.aj 8 l):=by
  cases l<;>first | exact ok _ (by simp) | contradiction
 have h:=dF.z0 adj a [] (uX f bg) iI M (lq ab) b 0
 rw [Si] at h
 exact tf h
def u2 (n:H):=2*n^2+7*n+5+dF.dH n
include ok in
def OL (a:qZ3 n):
  Sa (Sc M) (cfg (ab .ep) (aa adj (al (aB a)) [] 0 0 0 bg))
   (Y (cfg (ab .aK) (aa adj (al (aB a)) [] (cost adj a) (n*n) 0 bg)))
   (u2 n):=by
 let r:=al (aB a)
 have c:=bf.v8 M Af (ab .ep) (ab .qU) (ab .ie)
  (ok .ep (by decide)) (ok .qU (by decide)) (aa adj r [] 0 0 0 bg) n 0
 simp only [Si] at c
 have e:=bf.LI M ek (ab .ie) (ab .gO) (ab .fC)
  (ab .gP) (ab .q6) (ok .ie (by decide)) (ok .gO (by decide)) (ok .fC (by decide))
  (ok .gP (by decide)) (aa adj r [] 0 0 n bg) n n 0
 simp only [Si] at e
 let b:=aa adj r [] 0 (n*n) n bg
 have d:=erase M ab ok .q6 (.bq .ao) 17 b (aa adj r [] 0 (n*n) 0 bg) (n+1)
 exact b9 (bj (bj (bj (tf (v:=aa adj r [] 0 0 n bg) c) (tf (v:=b) e)) d)
  (pU M ab ok adj bg a (n*n))) (by unfold u2;ring_nf;omega)
def uk (n:H):=5*n^2+5+dF.dH n
include ok in
def Kv (c b:qZ3 n) (d:H):
  Sa (Sc M)
   (cfg (ab .pg) (aa adj (al (aB c)) (al (aB b)) (cost adj c) d 0 bg))
   (Y (cfg (ab .aK) (aa adj (al (aB b)) [] (cost adj b) d 0 bg))) (uk n):=by
 let o:=al (aB c)
 let w:=al (aB b)
 let a:=cost adj c
 have g:=erase M ab ok .pg .fA 12 (aa adj o w a d 0 bg) (aa adj [] w a d 0 bg) (o.length+1)
 have f:=ck.eI M xQ (ab .fA) (ab .rD)
  (ab (.i1 true)) (ok .fA (by decide)) (ok .rD (by decide))
  (aa adj [] w a d 0 bg) w []
 rw [Sj] at f
 let e:oE M _ _ _ _ (2*w.length+2):=⟨⟨_,f⟩,le_rfl⟩
 have h:=AD M ab ok adj bg true w w a d
 have h₁:o.length<=n^2:=b0.eC c
 have h₂:w.length<=n^2:=b0.eC b
 have h₃:a<=n^2:=by simpa only [pow_two] using bV.lL adj c
 exact b9 (bj (bj (bj g (tf e)) h) (pU M ab ok adj bg b d))
  (by unfold uk;omega)
def ki (n:H):=3*n^2+3
include ok in
def Dq (b:qZ3 n) (c:H) (g:c<=n*n) (w:H0) (e:w.length<=n^2):
  Sa (Sc M)
   (cfg (ab (.i1 false)) (aa adj (al (aB b)) w (cost adj b) c 0 bg))
   (Y (cfg (ab .ag) (aa adj (al (aB b)) [] 0 0 0 bg))) (ki n):=by
 let r:=al (aB b)
 let a:=cost adj b
 have f:=AD M ab ok adj bg false r w a c
 have d:=erase M ab ok .q5 .ag 16 (aa adj r [] 0 c 0 bg) (aa adj r [] 0 0 0 bg) (c+1)
 have h:a<=n*n:=bV.lL adj b
 exact b9 (bj f d) (by unfold ki;rw [pow_two] at e ⊢;omega)
include ok in
def A5 (a:qZ3 n) (f:H):
  oE M (ab .aK)
   (ab (if f=0 then .i1 false else .aF (.aK true)))
   (aa adj (al (aB a)) [] (cost adj a) f 0 bg)
   (aa adj (al (aB a)) [] (cost adj a) (f-1) 0 bg) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Y (Sd (M (ab .aK)) false _)=_
 rw [ok .aK (by decide)]
 cases f with
 | zero=>
  change Y (cfg _ (Sb _ 16 []))=Y (cfg _ _)
  congr 2
  funext j;fin_cases j<;>rfl
 | succ f=>
  change Y (cfg _ (Sb _ 16 (af f)))=Y (cfg _ _)
  congr 2
  funext j;fin_cases j<;>rfl
lemma Kj (a:qZ3 n):
  dI.gN n (fM adj) (aB a)=
   (bV.gN (cost adj) a).map aB:=by
 simpa only [ch.nt] using
  dI.BB n (fM adj) a
include ok in
def Om (a:qZ3 n) (c:H):
  Sa (Sc M)
   (cfg (ab (.aF (.aK true))) (aa adj (al (aB a)) [] (cost adj a) c 0 bg))
   (match bV.gN (cost adj) a with
    | none=>Y (cfg (ab (.i1 false)) (aa adj (al (aB a)) (al (aB a)) (cost adj a) c 0 bg))
    | some σ=>some (cfg (ab .pg) (aa adj (al (aB a)) (al (aB σ)) (cost adj a) c 0 bg)))
   (kO.lh n n):=by
 have d:kO.cI M (uW ab):=by
  intro l hl
  cases l<;>first | exact ok _ (by simp) | exact (hl _ rfl).elim
 have b:=kO.Ik M (uW ab) d adj a (AT c 0 bg)
 rw [Kj] at b
 cases h:bV.gN (cost adj) a<;>
  simpa [h,kO.aO,kO.a5,aa,uW] using b
def uT (n:H):=1+kO.lh n n+uk n
def pw (n a:H):=a*uT n+(1+ki n)
include ok in
def Ow (a:qZ3 n) (c:H) (d:c<=n*n):
  Sa (Sc M)
   (cfg (ab .aK) (aa adj (al (aB a)) [] (cost adj a) c 0 bg))
   (Y (cfg (ab .ag) (aa adj (al (aB (bV.dX (cost adj) c a))) [] 0 0 0 bg)))
   (pw n c):=by
 induction c generalizing a with
 | zero=>
  have t:=A5 M ab ok adj bg a 0
  simp only [Nat.zero_sub] at t
  exact b9 (bj t (Dq M ab ok adj bg a 0 d [] (TX _))) (by simp [pw])
 | succ f ih=>
  have b:f<=n*n:=by omega
  have t:=A5 M ab ok adj bg a (f+1)
  simp only [Ur,if_false,Nat.add_sub_cancel] at t
  have aF:=Om M ab ok adj bg a f
  cases win:bV.gN (cost adj) a with
  | none=>
   rw [win] at aF
   simp only [bV.dX,win]
   exact b9 (bj (bj t aF)
    (Dq M ab ok adj bg a f b _ (b0.eC a)))
    (by unfold pw uT;rw [SF];omega)
  | some σ=>
   rw [win] at aF
   simp only [bV.dX,win]
   exact b9 (bj (bj (bj t aF) (Kv M ab ok adj bg a σ f)) (ih σ b))
    (by unfold pw uT;rw [SF];omega)
def bH (n:H):=u2 n+pw n (n*n)
lemma ER (n:H):
  bH n=13*n^8+4*n^7+33*n^6+22*n^5+43*n^4+20*n^3+25*n^2+13*n+12:=by
 unfold bH u2 pw uT uk ki dF.dH
 rw [kO.MB]
 ring
lemma ET{n N:H}(h:n^2<=N):bH n<=185*(N+1)^4:=by
  have a (k : H) (hk : k<=8) : n^k <= (N+1)^4 := by
    by_cases c : n=0
    · subst n
      cases k with
   | zero=>simpa only [pow_zero] using (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 4 (Ur N)))
   | succ k=>simp
    calc
      n^k <= n^8 := Nat.pow_le_pow_right (Sm c) hk
   _=(n^2)^4:=by ring
   _<=(N+1)^4:=TE (by omega) _
  have b (i : Z 9) : n^i.val <= (N+1)^4 := a _ (by omega)
  norm_num [Fin.forall_fin_succ] at b
  rw [ER]
  omega
include ok in
def o6 (a:qZ3 n):
  Sa (Sc M) (cfg (ab .ep) (aa adj (al (aB a)) [] 0 0 0 bg))
   (Y (cfg (ab .ag) (aa adj (al (aB (bV.dX (cost adj) (n*n) a))) [] 0 0 0 bg)))
   (bH n):=
 bj (OL M ab ok adj bg a) (Ow M ab ok adj bg a (n*n) le_rfl)
include ok in
def Iu:Sa (Sc M)
  (cfg (ab .ep) (aa adj (al (dI.e9 n (fM adj))) [] 0 0 0 bg))
  (Y (cfg (ab .ag) (aa adj (al (dI.gq n (fM adj))) [] 0 0 0 bg))) (bH n):=by
 let c:=bV.lj (bV.nQ adj)
 have a:dI.e9 n (fM adj)=aB c:=by
  rw [dI.zW]
  simp only [ch.nt]
  rfl
 have b:=dI.C6 n (fM adj) (n*n) c
 simp only [ch.nt] at b
 rw [dI.gq,a,b]
 exact o6 M ab ok adj bg c
def aC:FinTM2 where
 K:=ah
 k₀:=12
 k₁:=12
 Γ _:=aQ
 Λ:=ak
 main:=.ep
 σ:=Bool
 initialState:=false
 m:=ax id
def Ln{n:H}(a:qZ2 n) (b:qZ1 (Z 2)):
  Sa aC.step
   (cfg ak.ep (aa a (al (dI.e9 n (fM a))) [] 0 0 0 b))
   (Y (cfg ak.ag (aa a (al (bV.iB ⟨n,a⟩)) [] 0 0 0 b))) (bH n):=by
 rw [<-dI.Eh a]
 exact Iu (ax id) id (fun _ _=>rfl) a b
end iO
end
section
namespace eo
open Computability Turing
open a7 (aQ ay af)
open bf (cfg)
open dV (aq dd fB j5)
open bJ (al)
open bX (aS aE)
open hF (dz dy)
open jv (dJ eH)
abbrev ah:=fT.ah⊕Z 4
abbrev ak:=fT.ak⊕iO.ak
abbrev ag:ak:=.inr .ag
abbrev lk:ah:=.inl fT.lk
abbrev nF:ah:=.inl fT.nF
abbrev gl (p:e6.ah):ah:=.inl (.inl (.inl p))
abbrev acc (i:Z 6):ah:=.inl (.inl (.inr i))
abbrev e9 (i:Z 9):ah:=.inl (.inr i)
abbrev nY:ah:=gl e6.k9
def ij (a:fT.ak):ak:=
 if a=fT.ag then .inr .ep else .inl a
def K9:(Z 20⊕Z 5)->ah
 | .inl i=>![e9 0,nY,e9 1,gl e6.iZ,
  gl none,e9 2,e9 3,e9 4,e9 5,.inr 0,.inr 1,e9 8,lk,
  .inr 2,.inr 3,gl (Y none),acc 2,acc 5,acc 3,acc 4] i
 | .inr i=>![gl e6.mT,gl e6.mH,
  acc 0,acc 1,nF] i
def K8:ah->(Z 20⊕Z 5)
 | .inl (.inl (.inl none))=>.inl 4
 | .inl (.inl (.inl (Y none)))=>.inl 15
 | .inl (.inl (.inl (Y (Y i))))=>![.inl 1,.inl 3,.inr 0,.inr 1] i
 | .inl (.inl (.inr i))=>![.inr 2,.inr 3,.inl 16,.inl 18,.inl 19,.inl 17] i
 | .inl (.inr i)=>![.inl 0,.inl 2,.inl 5,.inl 6,.inl 7,.inl 8,.inr 4,.inl 12,.inl 11] i
 | .inr i=>![.inl 9,.inl 10,.inl 13,.inl 14] i
def pD:(Z 20⊕Z 5) ≃ ah:=
 ⟨K9,K8,by decide,by decide⟩
def ou (a:iO.ak):ay (Z 20⊕Z 5) iO.ak:=
 dd id (iO.ax id a)
def aj:ak->ay ah ak
 | .inl pc=>dd ij (fT.aj pc)
 | .inr pc=>bW.bd pD Tg (ou pc)
def aC:FinTM2 where
 K:=ah
 k₀:=nY
 k₁:=lk
 Γ _:=aQ
 Λ:=ak
 main:=.inl fT.aC.main
 σ:=Bool
 initialState:=false
 m:=aj
def aa (c:H0) (n a b x y k t:H) (d e:H0):qZ1 ah:=
 aq (fT.aa c n a b x y k t d e) (fun _:Z 4=>[])
private def r7 (a b x y:H) (d:H0):qZ1 (Z 5):=
 ![af a,af b,af x,af y,d]
lemma nX{n:H}(c:qZ2 n) (a b x y k t:H) (d r:H0):
  aq (iO.aa c r [] 0 0 0 ![af k,af t]) (r7 a b x y d)
   ∘pD.symm=aa (aS c) n a b x y k t d r:=by
  funext p
  rcases p with ((h | i) | j) | e
  · rcases h with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases e <;> rfl
private lemma ry (w:H0):
    initList aC w = fB ij (fun _ : Z 4 => []) (initList fT.aC w) := by
  unfold initList fB
  congr 1
  funext p
  rcases p with ((h | i) | j) | e
  · rcases h with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  · rfl
  · rfl
  · rfl
def result (a b:H){n:H}(c:qZ2 n):aC.Cfg:=
 let x:=dz a
 let y:=dy b
 cfg ag (aa (aS c) n a b x y (dJ x y) (eH x y)
  (al (dv.dK c)) (al (bV.iB ⟨n,c⟩)))
def Lb{n:H}(c:qZ2 n) (a b x y k t:H) (d:H0):
  Sa aC.step
   (cfg (Tg .ep:ak) (aa (aS c) n a b x y k t d
    (al (dI.e9 n (aS c)))))
   (Y (cfg ag (aa (aS c) n a b x y k t d (al (bV.iB ⟨n,c⟩)))))
   (iO.bH n):=by
 let f:qZ1 (Z 2):=![af k,af t]
 let e:=r7 a b x y d
 have g:=j5 id e (iO.ax id) ou .ag rfl (fun _ _=>rfl)
  _ _ rfl (iO.Ln c f)
 have h:=bW.eY pD Tg ou aj .ag rfl (fun _ _=>rfl)
  _ _ rfl g
 change Sa aC.step (cfg (Tg .ep:ak)
  ((aq (iO.aa c (al (dI.e9 n (aS c))) [] 0 0 0 f) e)
   ∘pD.symm)) (Y (cfg ag ((aq (iO.aa c
    (al (bV.iB ⟨n,c⟩)) [] 0 0 0 f) e)∘pD.symm))) _ at h
 rw [<-nX c a b x y k t d (al (dI.e9 n (aS c))),
  <-nX c a b x y k t d (al (bV.iB ⟨n,c⟩))]
 exact h
def gR (a b:H){n:H}(c:qZ2 n):=
 (8*(aE a b c).length+4*(a+b)+fS.pK a b+
  iw.bF n)+iO.bH n
noncomputable def sy (a b:H){n:H}(c:qZ2 n):
  Sa aC.step (initList aC (aE a b c))
   (Y (result a b c)) (gR a b c):=by
 have f (l:fT.ak) (hl:l≠fT.ag):
   aj (ij l)=dd ij (fT.aj l):=by
  simp [ij,hl,aj]
 have e:=j5 ij (fun _:Z 4=>[]) fT.aj aj
  fT.ag rfl f _ _ rfl (fT.sy a b c)
 rw [ry]
 let x:=dz a
 let y:=dy b
 let k:=dJ x y
 let t:=eH x y
 let d:=al (dv.dK c)
 change Sa aC.step (fB ij (fun _:Z 4=>[])
  (initList fT.aC (aE a b c)))
  (Y (cfg (Tg .ep:ak) (aa (aS c) n a b x y k t d
   (al (dI.e9 n (aS c)))))) _ at e
 exact e5.bj e (Lb c a b x y k t d)
noncomputable def dt (a b:H):qZ6:=
 fT.dt a b+SW 185*(TA+1)^4
lemma lG (a b:H){n:H}(c:qZ2 n):
  gR a b c<=(dt a b).eval (aE a b c).length:=by
 have d:=fT.lG a b c
 have e:=iO.ET (bX.uw a b c)
 simpa only [gR,dt,Tc,TF,Uv,
  TQ,TR,Polynomial.eval_one] using SJ d e
end eo
end
section
namespace lA
open Turing Computability
open a7 (aQ ay af aL an)
open bf (cfg AddPorts)
open bJ (al a0)
open b3 (next bI)
inductive bb where
 | source | aF | aZ | target | cY | tmp deriving DecidableEq
instance:Fintype bb where
 elems:={.source,.aF,.aZ,.target,.cY,.tmp}
 complete x:=by cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
inductive ak where
 | aA | c4 | aK | take | compare | aJ (o:Ordering)
 | mA (hit:Bool) | o3 | cO | ag
 deriving DecidableEq,Fintype
def bY (m:H):AddPorts (ah m):=
 ⟨.inl .source,.inl .aF,.inl .tmp,by simp,by simp,by simp⟩
def hV (m:H):AddPorts (ah m):=
 ⟨.inl .aZ,.inl .target,.inl .tmp,by simp,by simp,by simp⟩
def qM (a:Bool):ak:=if a then .o3 else .cO
def ax{b:Type}(m:H) (a:ak->b):ak->ay (ah m) b
 | .aA=>ck.dB (bY m) (a .aA) (a .c4)
 | .c4=>ck.dW (bY m) (a .c4) (a .aK)
 | .aK=>.peek (.inl .aF) (fun _ s=>s.isSome)
  (.branch id (an (a .take)) (an (a .ag)))
 | .take=>et.pZ (.inl .aF) (.inl .aZ) (a .take) (a .compare)
 | .compare=>d3.eT (hV m) (a .compare) (fun o=>a (.aJ o))
 | .aJ o=>d3.eW (hV m) (a (.aJ o))
  (a (.mA (decide (o=.eq))))
 | .mA h=>a9.bR (.inl .aZ) (a (.mA h)) (a (qM h))
 | .o3=>a9.bR (.inl .aF) (a .o3) (a .ag)
 | .cO=>.push (.inl .cY) (fun _=>aL) (an (a .aK))
 | .ag=>.halt
def cI{m:H}{a:Type}(M:a->ay (ah m) a) (b:ak->a):=
 ∀ l,l≠.ag->M (b l)=ax m b l
def aa{m:H}(source aF:H0) (x q i:H) (a:qZ1 (Z m)):qZ1 (ah m)
 | .inl .source=>source | .inl .aF=>aF | .inl .aZ=>af x
 | .inl .target=>af q | .inl .cY=>af i | .inl .tmp=>[]
 | .inr j=>a j
def aW{m Λ}(l:Λ) (source aF:H0) (x q i:H) (a:qZ1 (Z m)):=
 cfg l (aa source aF x q i a)
private lemma a4{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (a:f^[i] x=y) (b:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk,Sf,a,b]
section Frames
variable{m:H}(source aF:H0) (x q i:H) (ai:qZ1 (Z m))
@[simp] private lemma IM:aa source aF x q i ai (.inl .aZ)=af x:=rfl
@[simp] private lemma IK:aa source aF x q i ai (.inl .aF)=aF:=rfl
@[simp] private lemma OK (y:H):
  Sb (aa source aF x q i ai) (.inl .aZ) (af y)=aa source aF y q i ai:=by
 funext k
 rcases k with s | j
 · cases s<;>rfl
 · rfl
@[simp] private lemma F9:
  Sb (aa source aF x q i ai) (.inl .aZ) []=aa source aF 0 q i ai:=
 OK source aF x q i ai 0
@[simp] private lemma OI (aE:H0):
  Sb (aa source aF x q i ai) (.inl .aF) aE=aa source aE x q i ai:=by
 funext k
 rcases k with s | j
 · cases s<;>rfl
 · rfl
lemma Pz:
  bI (aa source [] 0 q i ai) (.inl .aF) (.inl .aZ) aF (af x)=
   aa source aF x q i ai:=by
 funext k
 rcases k with s | j
 · cases s<;>rfl
 · rfl
lemma Gl:
  (hV m).aq (aa source aF 0 0 i ai) (af x) (af q) []=
   aa source aF x q i ai:=by
 funext k
 rcases k with s | j
 · cases s<;>rfl
 · rfl
private lemma o8 (a b:H0):
  (bY m).aq (aa [] [] 0 q i ai) a b []=aa a b 0 q i ai:=by
 funext k
 rcases k with s | j
 · cases s<;>rfl
 · rfl
end Frames
variable{m:H}{Λ:Type}(M:Λ->ay (ah m) Λ) (ab:ak->Λ)
 (ok:cI M ab) (ai:qZ1 (Z m))
include ok in
lemma PA (source a:H0) (x q i:H):
  (next (Sc M))^[x+1] (Y (aW (ab .take) source (a0 x++a) 0 q i ai))=
   Y (aW (ab .compare) source a x q i ai):=by
 have h:=et.yS M (by simp:(Sum.inl bb.aF:ah m)≠.inl .aZ)
  (ab .take) (ab .compare) (ok .take (by decide)) (aa source [] 0 q i ai) x 0 a
 simpa only [Pz,Si,aW] using h
include ok in
private lemma tI (source aF:H0) (x q i:H):
  (next (Sc M))^[2*min x q+2] (Y (aW (ab .compare) source aF x q i ai))=
   Y (aW (ab (.mA (decide (x=q)))) source aF x q i ai):=by
 have h:=d3.qS M (hV m) (ab .compare)
  (fun o=>ab (.aJ o)) (fun o=>ab (.mA (decide (o=.eq))))
  (ok .compare (by decide)) (fun o=>ok (.aJ o) (by simp)) (aa source aF 0 0 i ai) x q
 rw [Gl] at h
 have e:decide (compare x q=Ordering.eq)=decide (x=q):=by
  simp only [Sy]
  split_ifs<;>simp_all<;>omega
 simpa only [e,aW] using h
include ok in
lemma F8 (a:Bool) (source aF:H0) (x q i:H):
  (next (Sc M))^[x+1] (Y (aW (ab (.mA a)) source aF x q i ai))=
   Y (aW (ab (qM a)) source aF 0 q i ai):=by
 have h:=a9.da M (.inl .aZ) (ab (.mA a))
  (ab (qM a)) (ok (.mA a) (by simp)) (aa source aF x q i ai)
 simpa only [IM,af,Sn,F9,
  aW,cfg,a9.aG] using h
include ok in
lemma F6 (source aF:H0) (q i:H):
  (next (Sc M))^[aF.length+1] (Y (aW (ab .o3) source aF 0 q i ai))=
   Y (aW (ab .ag) source [] 0 q i ai):=by
 have h:=a9.da M (.inl .aF) (ab .o3)
  (ab .ag) (ok .o3 (by decide)) (aa source aF 0 q i ai)
 simpa only [IK,OI,aW,cfg,a9.aG] using h
def cQ (q:H):qZ5->H
 | []=>1
 | x::xs=>((1+(x+1))+(2*min x q+2))+(x+1)+
  if x=q then (al xs).length+1 else 1+cQ q xs
include ok in
lemma kH (source:H0) (q:H) (a:qZ5) (i:H):
  (next (Sc M))^[cQ q a] (Y (aW (ab .aK) source (al a) 0 q i ai))=
   Y (aW (ab .ag) source [] 0 q (i+a.idxOf q) ai):=by
  induction a generalizing i with
  | nil => simp [cQ,aW,next,cfg,Sc,ok .aK (by decide),ax,Sd,an,al]
  | cons x a ih =>
    have first : (next (Sc M))^[1] (Y (aW (ab .aK) source (al (x::a)) 0 q i ai)) =
        Y (aW (ab .take) source (a0 x ++ al a) 0 q i ai) := by
      cases x <;> simp [aW,next,cfg,Sc,ok .aK (by decide),ax,Sd,an,aa,a0,af,Sg]
    have c := PA M ab ok ai source (al a) x q i
    have e := tI M ab ok ai source (al a) x q i
    have l := F8 M ab ok ai (decide (x=q)) source (al a) x q i
    have d := a4 (a4 (a4 first c) e) l
    by_cases b : x=q
    · simp only [b,decide_true,qM,if_true] at d
      have g := F6 M ab ok ai source (al a) q i
      have h := a4 d g
      simpa [cQ,b] using h
    · simp only [b,decide_false,qM,SC,if_false] at d
      have f : (next (Sc M))^[1] (Y (aW (ab .cO) source (al a) 0 q i ai)) =
          Y (aW (ab .aK) source (al a) 0 q (i+1) ai) := by
        simp [aW,next,cfg,Sc,ok .cO (by decide),ax,Sd,an]
        funext k
        rcases k with s | j
        · cases s <;> rfl
        · rfl
      have h := a4 d (a4 f (ih (i+1)))
      simpa [cQ,b,List.idxOf_cons_ne a b,SH,Sk,TC] using h
def bt (a:qZ5) (q:H):=2*(al a).length+2+cQ q a
include ok in
lemma Kl (a:qZ5) (q:H):
  (next (Sc M))^[bt a q] (Y (aW (ab .aA) (al a) [] 0 q 0 ai))=
   Y (aW (ab .ag) (al a) [] 0 q (a.idxOf q) ai):=by
 have b:=ck.eI M (bY m) (ab .aA) (ab .c4)
  (ab .aK) (ok .aA (by decide)) (ok .c4 (by decide)) (aa [] [] 0 q 0 ai) (al a) []
 rw [o8,o8,Sj] at b
 have c:=kH M ab ok ai (al a) q a 0
 simpa only [Si,aW,bt] using a4 b c
lemma yy (q:H) (a:qZ5):cQ q a<=7*(al a).length+1:=by
 induction a with
 | nil=>simp [cQ]
 | cons x a ih=>
  have b:=UD x q
  simp only [cQ,bJ.jk,Su,
   bJ.k5]
  split_ifs<;>omega
lemma mb (a:qZ5) (q:H):bt a q<=9*(al a).length+3:=by
 have h:=yy q a
 unfold bt
 omega
abbrev aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .source
 k₁:=.inl .cY
 Γ _:=aQ
 Λ:=ak
 main:=.aA
 σ:=Bool
 initialState:=false
 m:=ax m id
def Km (a:qZ5) (q:H) (b:qZ1 (Z m)):
  Sa (aC m).step (aW ak.aA (al a) [] 0 q 0 b)
   (Y (aW ak.ag (al a) [] 0 q (a.idxOf q) b)) (9*(al a).length+3):=
 ⟨⟨_,Kl (ax m id) id (fun _ _=>rfl) b a q⟩,mb a q⟩
def Kz{n:H}(a:qZ3 n) (v:Z n) (b:qZ1 (Z m)):
  Sa (aC m).step
   (aW ak.aA (al (ch.aB a)) [] 0 v 0 b)
   (Y (aW ak.ag (al (ch.aB a)) [] 0 v (a.symm v) b))
   (9*n^2+3):=by
 have h:=Km (ch.aB a) v b
 rw [ch.Ki] at h
 refine{h with steps_le_m:=h.steps_le_m.trans ?_}
 exact TN (SD _ (b0.eC a)) _
end lA
end
section
namespace hK
open Turing Computability
open a7 (ay aQ af)
open bf (cfg AddPorts cJ)
open cy (bB)
open e5 (bj b9)
open d1 (dA)
open bJ (al)
open bX (aS)
open ch (aB)
set_option maxHeartbeats 260000 in
abbrev ah:=Z 14
set_option maxHeartbeats 260000 in
abbrev vO:=lA.ak
set_option maxHeartbeats 260000 in
abbrev j6:=b5.ak
set_option maxHeartbeats 260000 in
def oc:lA.ah 8 ≃ ah where
 toFun
  | .inl .source=>8
  | .inl .aF=>11
  | .inl .aZ=>12
  | .inl .target=>9
  | .inl .cY=>5
  | .inl .tmp=>2
  | .inr i=>![0,1,3,4,6,7,10,13] i
 invFun:=![.inr 0,.inr 1,.inl .tmp,.inr 2,.inr 3,.inl .cY,.inr 4,.inr 5,.inl .source,.inl .target,.inr 6,.inl .aF,.inl .aZ,.inr 7]
 left_inv:=by decide
 right_inv:=by decide
set_option maxHeartbeats 260000 in
def ug (a:Bool):lA.ah 8 ≃ ah:=
 if a then (oc.trans (Equiv.swap 9 10)).trans (Equiv.swap 5 6) else oc
set_option maxHeartbeats 260000 in
def tb:b5.ah 6 ≃ ah where
 toFun
  | .inl .cD=>0
  | .inl .bm=>1
  | .inl .cV=>2
  | .inl .aO=>3
  | .inl .aD=>4
  | .inl .row=>5
  | .inl .cz=>6
  | .inl .kG=>7
  | .inr i=>![8,9,10,11,12,13] i
 invFun:=![.inl .cD,.inl .bm,.inl .cV,.inl .aO,.inl .aD,.inl .row,.inl .cz,.inl .kG,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5]
 left_inv:=by decide
 right_inv:=by decide
set_option maxHeartbeats 260000 in
inductive gG where
 | cY (cz:Bool) (l:vO) | cD (l:j6) | dx | fv
 deriving DecidableEq,Fintype
set_option maxHeartbeats 260000 in
def uf (a:Bool) (b:gG->Λ):vO->Λ
 | .ag=>if a then b (.cD .aA) else b (.cY true .aA)
 | l=>b (.cY a l)
set_option maxHeartbeats 260000 in
def iz (a:gG->Λ):j6->Λ
 | .ag=>a .dx
 | l=>a (.cD l)
set_option maxHeartbeats 260000 in
def r4 (a:gG->Λ) (b:Λ):gG->ay ah Λ
 | .cY col l=>bW.bd (ug col) (uf col a) (lA.ax 8 id l)
 | .cD l=>bW.bd tb (iz a) (b5.aj 6 l)
 | .dx=>a9.bR 5 (a .dx) (a .fv)
 | .fv=>a9.bR 6 (a .fv) b
set_option maxHeartbeats 260000 in
def aa (n:H) (b f:H0) (u v a c:H) (d e:H0):qZ1 ah:=
 ![[],b,[],d,af n,af a,af c,[],f,af u,af v,[],[],e]
set_option maxHeartbeats 260000 in
def gT{n:H}(a:qZ2 n) (b:qZ3 n) (u v:Z n):=
 a (b.symm u) (b.symm v)
set_option maxHeartbeats 260000 in
def zR (c:Bool) (n:H) (a f:H0) (q g i e:H) (b d:H0):=
 if c then aa n a f g q e i b d else aa n a f q g i e b d
set_option maxHeartbeats 260000 in
def BC (n:H) (a b:H0) (e d:H) (c:H0):qZ1 (Z 8):=
 ![[],a,b,af n,af d,[],af e,c]
set_option maxHeartbeats 260000 in
lemma BD (a:Bool) (n:H) (b f:H0) (q g i e:H) (c d:H0):
  lA.aa f [] 0 q i (BC n b c g e d)∘(ug a).symm=
   zR a n b f q g i e c d:=by
 funext j
 cases a<;>fin_cases j<;>rfl
set_option maxHeartbeats 260000 in
def zH (b:H0) (u v:H) (a:H0):qZ1 (Z 6):=
 ![b,af u,af v,[],[],a]
set_option maxHeartbeats 260000 in
lemma zI (n:H) (b f:H0) (u v a c:H) (d e:H0):
  b5.aa n a c 0 b d (zH f u v e)∘tb.symm=
   aa n b f u v a c d e:=by
 funext j
 fin_cases j<;>rfl
section hE
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:gG->Λ) (ag:Λ)
 (ok:∀ l,M (ab l)=r4 ab ag l){n:H}
 (adj:qZ2 n) (π:qZ3 n) (bg:H0)
include ok in
set_option maxHeartbeats 260000 in
def BI (a:Bool) (q:Z n) (e d:H) (c:H0):
  let b:=fun i=>zR a n (aS adj) (al (aB π)) q e i d c bg
  Sa (Sc M) (cfg (ab (.cY a .aA)) (b 0))
   (Y (cfg (if a then ab (.cD .aA) else ab (.cY true .aA)) (b (π.symm q)))) (9*n^2+3):=by
 let f:=BC n (aS adj) c e d bg
 have g (l:vO) (hl:l≠.ag):M (uf a ab l)=
   bW.bd (ug a) (uf a ab) (lA.ax 8 id l):=by
  cases l<;>first | exact ok _ | contradiction
 have h:=bW.eY (ug a) (uf a ab)
  (lA.ax 8 id) M .ag rfl g _ _ rfl (lA.Kz π q f)
 dsimp only
 rw [<-BD a n (aS adj) (al (aB π)) q e 0 d c bg,
  <-BD a n (aS adj) (al (aB π)) q e (π.symm q) d c bg]
 exact h
include ok in
set_option maxHeartbeats 260000 in
private def v9 (u v:H) (c a:Z n) (d:H0):
  let b:=fun w=>aa n (aS adj) (al (aB π)) u v c a w bg
  Sa (Sc M) (cfg (ab (.cD .aA)) (b d))
   (Y (cfg (ab .dx) (b (.bit (adj c a)::d)))) (5*n^2+4*n):=by
 have e (l:j6) (hl:l≠.ag):M (iz ab l)=
   bW.bd tb (iz ab) (b5.aj 6 l):=by
  cases l<;>first | exact ok _ | contradiction
 have h:=bW.eY tb (iz ab)
  (b5.aj 6) M .ag rfl e _ _ rfl
  (b5.kU adj c a d (zH (al (aB π)) u v bg))
 dsimp only
 rw [<-zI n (aS adj) (al (aB π)) u v c a d bg,
  <-zI n (aS adj) (al (aB π)) u v c a (.bit (adj c a)::d) bg]
 exact h
set_option maxHeartbeats 260000 in
private lemma wJ (u v r c:H) (a:H0):
 Sb (aa n (aS adj) (al (aB π)) u v r c a bg) 5 []=
  aa n (aS adj) (al (aB π)) u v 0 c a bg:=by funext j;fin_cases j<;>rfl
set_option maxHeartbeats 260000 in
private lemma wH (u v r c:H) (a:H0):
 Sb (aa n (aS adj) (al (aB π)) u v r c a bg) 6 []=
  aa n (aS adj) (al (aB π)) u v r 0 a bg:=by funext j;fin_cases j<;>rfl
set_option maxHeartbeats 260000 in
def ji (n:H):=23*n^2+6*n+6
set_option maxHeartbeats 260000 in
lemma MA (n r c:H) (a:r<n) (b:c<n):
  ((9*n^2+3)+(9*n^2+3)+(5*n^2+4*n))+((r+1)+(c+1))<=ji n:=by
 unfold ji
 omega
include ok in
set_option maxHeartbeats 260000 in
def FZ (u v:H) (r c:Z n) (w:H0):
  let b:=fun i j=>aa n (aS adj) (al (aB π)) u v i j w bg
  Sa (Sc M) (cfg (ab .dx) (b r c))
   (Y (cfg ag (b 0 0))) ((r.val+1)+(c.val+1)):=by
 let b:=fun i j=>aa n (aS adj) (al (aB π)) u v i j w bg
 have a:=a9.da M 5 (ab .dx) (ab .fv) (ok .dx) (b r c)
 change (b3.next (Sc M))^[(af r.val).length+1] (Y (cfg (ab .dx) (b r c)))=
  Y (cfg (ab .fv) (Sb (b r c) 5 [])) at a
 rw [show Sb (b r c) 5 []=b 0 c from wJ adj π bg u v r c w,
   show (af r.val).length=r.val by simp [af]] at a
 let f:Sa (Sc M) (cfg (ab .dx) (b r c))
  (Y (cfg (ab .fv) (b 0 c))) (r.val+1):=⟨⟨_,a⟩,le_rfl⟩
 have d:=a9.da M 6 (ab .fv) ag (ok .fv) (b 0 c)
 change (b3.next (Sc M))^[(af c.val).length+1] (Y (cfg (ab .fv) (b 0 c)))=
  Y (cfg ag (Sb (b 0 c) 6 [])) at d
 rw [show Sb (b 0 c) 6 []=b 0 0 from wH adj π bg u v 0 c w,
   show (af c.val).length=c.val by simp [af]] at d
 let e:Sa (Sc M) (cfg (ab .fv) (b 0 c))
  (Y (cfg ag (b 0 0))) (c.val+1):=⟨⟨_,d⟩,le_rfl⟩
 exact bj f e
include ok in
set_option maxHeartbeats 260000 in
def yd (u v:Z n) (a:H0):
  let b:=fun w=>aa n (aS adj) (al (aB π)) u v 0 0 w bg
  Sa (Sc M) (cfg (ab (.cY false .aA)) (b a))
   (Y (cfg ag (b (.bit (gT adj π u v)::a)))) (ji n):=by
 let r:=π.symm u
 let c:=π.symm v
 let w:=.bit (adj r c)::a
 let b:=fun (x y:H) (o:H0)=>aa n (aS adj) (al (aB π)) u v x y o bg
 have d:Sa (Sc M) (cfg (ab (.cY false .aA)) (b 0 0 a))
   (Y (cfg (ab (.cY true .aA)) (b r 0 a))) (9*n^2+3):=
  BI M ab ag ok adj π bg false u v 0 a
 have f:Sa (Sc M) (cfg (ab (.cY true .aA)) (b r 0 a))
   (Y (cfg (ab (.cD .aA)) (b r c a))) (9*n^2+3):=
  BI M ab ag ok adj π bg true v u r a
 have g:Sa (Sc M) (cfg (ab (.cD .aA)) (b r c a))
   (Y (cfg (ab .dx) (b r c w))) (5*n^2+4*n):=
  v9 M ab ag ok adj π bg u v r c a
 have e:Sa (Sc M) (cfg (ab .dx) (b r c w))
   (Y (cfg ag (b 0 0 w))) ((r.val+1)+(c.val+1)):=
  FZ M ab ag ok adj π bg u v r c w
 exact b9 (bj (bj (bj d f) g) e) (MA n r c r.isLt c.isLt)
end hE
end hK
end
section
namespace qt
open Turing Computability
open a7 (aQ ay af)
open bf (cfg AddPorts cJ)
open cy (bB)
open d1 (dA)
open e5 (bj b9)
abbrev lF{A:Type}(b:H->H->A) (s:Bool) (i j:H):=
 if s then b j i else b i j
structure vM (K L:Type) [DecidableEq K] (m:H) where
 l2:L->ay K L
 aA:Bool->L
 aR:Bool->L
 bE:Bool->L
 eF:L
 ag:L
 aM:Bool->AddPorts K
 aa:H->H->H0->qZ1 K
 cp:∀ s,l2 (aA s)=cJ (aM s) (aA s) (aR s)
 bk:∀ s,l2 (aR s)=bB (aM s).tmp (aM s).src (aR s) (bE s)
 aK:∀ s,l2 (bE s)=dA (aM s).dst (if s then eF else aA true) (if s then bE false else ag)
 nJ:∀ s i j w,
  (aM s).aq (lF aa s 0 j w) (af m) (af i) []=lF aa s i j w∧
  Sb (lF aa s 0 j w) (aM s).dst (af i)=lF aa s i j w
def jr (m p:H):=(2*m+2)+(m*(1+p)+1)
variable{K L:Type}[DecidableEq K]{m:H}(d:vM K L m)
private abbrev Run (p:L) (b:qZ1 K) (q:L) (c:qZ1 K) (t:H):=
 Sa (Sc d.l2) (cfg p b) (Y (cfg q c)) t
private def vd (s:Bool) (j P:H) (c:qZ1 (Z m))
  (o:∀ i:Z m,∀ w,Run d (if s then d.eF else d.aA true) (lF d.aa s i j w)
   (d.bE s) (lF d.aa s i j (c i++w)) P) (w:H0):
  Run d (d.aA s) (lF d.aa s 0 j w) (if s then d.bE false else d.ag)
   (lF d.aa s 0 j ((St c).flatten++w)) (jr m P):=by
 let b:=lF d.aa s
 let a:=St c
 let l:=if s then d.eF else d.aA true
 let g:=if s then d.bE false else d.ag
 let k   (out : H0) := fun _ : Unit => b 0 j out
 have f (out q) : d1.aq                          (d.aM    s).dst (k   out) q ()=b q j out := (d.nJ     s q j out).2
 have v   (i : H) (hi : i <= m) (out : H0) :
   Run d (d.bE   s) (b i j out) g   (b 0 j ((a.take    i).flatten++out)) (i*(1+P)+1) := by
  induction i generalizing out with
  | zero=>
   have z:=d1.os d.l2 (d.aM s).dst (d.bE s) l g (d.aK s) (k out) ()
   rw [f] at z
   exact⟨⟨1,z⟩,by simp⟩
  | succ i ih=>
   let u:Z m:=⟨i,hi⟩
   have t:=d1.ma d.l2 (d.aM s).dst (d.bE s) l g (d.aK s) (k out) i ()
   rw [f,f] at t
   have p:Run d (d.bE s) (b (i+1) j out) l (b i j out) 1:=⟨⟨1,t⟩,le_rfl⟩
   have r:i< a.length:=by simpa only [a,TI] using u.isLt
   have e:(a.take (i+1)).flatten++out=(a.take i).flatten++(c u++out):=by
    rw [<-Uw r,List.flatten_append]
    simp [a,u,Sh]
   rw [e]
   exact b9 (bj (bj p (o u out)) (ih (by omega) (c u++out)))
    (by rw [SF];omega)
 have n:=bf.v8 d.l2 (d.aM s) (d.aA s) (d.aR s) (d.bE s)
  (d.cp s) (d.bk s) (b 0 j w) m 0
 rw [Si,(d.nJ               s 0 j w).1,(d.nJ     s m j w).1] at n
 have h := v   m le_rfl w
 rw [List.take_of_length_le (show a.length    <= m by simp [a])]    at h
 exact bj       n    h
def bm (P:H) (b:qZ2 m)
  (e:∀ u v:Z m,∀ w,Run d d.eF (d.aa u v w) (d.bE true)
   (d.aa u v (.bit (b u v)::w)) P) (w:H0):
  Run d (d.aA false) (d.aa 0 0 w) d.ag (d.aa 0 0 (bX.aS b++w))
   (jr m (jr m P)):=by
 let a (u:Z m):=St fun v=>Γ'.bit (b u v)
 apply vd d false 0 (jr m P) a
 intro u out
 have h:=vd d true u.val P (fun v=>[.bit (b u v)]) (e u) out
 have c:(St fun v:Z m=>[Γ'.bit (b u v)]).flatten=a u:=by
  change _=St _
  rw [show (St fun v:Z m=>[Γ'.bit (b u v)])=(a u).map (fun x=>[x]) by simp [a,SI]]
  exact List.flatMap_singleton' _
 rwa [c] at h
end qt
end
section
namespace hK
open Turing Computability
open a7 (ay aQ af)
open bf (cfg AddPorts cJ)
open cy (bB)
open e5 (bj b9)
open d1 (dA)
open bJ (al)
open bX (aS)
open ch (aB)
inductive ak where
 | aA (cz:Bool) | aR (cz:Bool) | bE (cz:Bool) | eF (l:gG) | ag
 deriving DecidableEq,Fintype
def c8 (a:Bool):ah:=if a then 10 else 9
def rK (a:Bool):AddPorts ah:=
 ⟨4,c8 a,2,by cases a<;>decide,by decide,by cases a<;>decide⟩
def jX (a:Bool):ak:=if a then .eF (.cY false .aA) else .aA true
def zero (a:Bool):ak:=if a then .bE false else .ag
def ax (a:ak->Λ):ak->ay ah Λ
 | .aA s=>cJ (rK s) (a (.aA s)) (a (.aR s))
 | .aR s=>bB 2 4 (a (.aR s)) (a (.bE s))
 | .bE s=>dA (c8 s) (a (jX s)) (a (zero s))
 | .eF l=>r4 (fun q=>a (.eF q)) (a (.bE true)) l
 | .ag=>.halt
def cI (M:Λ->ay ah Λ) (a:ak->Λ):=
 ∀ l,l≠.ag->M (a l)=ax a l
def rz (n a:H):=a*(1+ji n)+1
def iG (n:H):=(2*n+2)+rz n n
def rV (n a:H):=a*(1+iG n)+1
def dH (n:H):=(2*n+2)+rV n n
section Full
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:ak->Λ) (ok:cI M ab)
 {n:H}(adj:qZ2 n) (π:qZ3 n) (bg:H0)
private def wZ:qt.vM ah Λ n where
 l2:=M
 aA s:=ab (.aA s)
 aR s:=ab (.aR s)
 bE s:=ab (.bE s)
 eF:=ab (.eF (.cY false .aA))
 ag:=ab .ag
 aM:=rK
 aa:=fun u v out=>aa n (aS adj) (al (aB π)) u v 0 0 out bg
 cp s:=ok (.aA s) (by simp)
 bk s:=ok (.aR s) (by simp)
 aK s:=by cases s<;>exact ok _ (by simp)
 nJ s q j out:=by cases s<;>constructor<;>funext i<;>fin_cases i<;>rfl
include ok in
def x3 (a:H0):
  let b:=fun w=>aa n (aS adj) (al (aB π)) 0 0 0 0 w bg
  Sa (Sc M) (cfg (ab (.aA false)) (b a))
   (Y (cfg (ab .ag) (b (aS (gT adj π)++a)))) (dH n):=by
 exact qt.bm (wZ M ab ok adj π bg) (ji n) (gT adj π)
  (yd M (fun l=>ab (.eF l)) (ab (.bE true)) (fun l=>ok (.eF l) (by simp)) adj π bg) a
end Full
lemma wv (n:H):dH n=23*n^4+6*n^3+9*n^2+6*n+3:=by
 unfold dH rV iG rz ji
 ring
lemma wx{n N:H}(d:n^2<=N):dH n<=47*(N+1)^2:=by
 have a:n<=N+1:=by nlinarith
 have b:n^4<=(N+1)^2:=by
  rw [show n^4=(n^2)^2 by ring]
  exact TE (by omega) _
 have c:n^3<=(N+1)^2:=by
  rw [show n^3=n^2*n by ring,pow_two (N+1)]
  exact UX (by omega) a
 have e:N+1<=(N+1)^2:=by nlinarith
 rw [wv]
 omega
def aC:FinTM2 where
 K:=ah
 k₀:=1
 k₁:=3
 Γ _:=aQ
 Λ:=ak
 main:=.aA false
 σ:=Bool
 initialState:=false
 m:=ax id
def xZ{n:H}(a:qZ2 n) (c:qZ3 n) (b d:H0):
  Sa aC.step
   (cfg (ak.aA false) (aa n (aS a) (al (aB c)) 0 0 0 0 b d))
   (Y (cfg ak.ag (aa n (aS a) (al (aB c)) 0 0 0 0
    (aS (gT a c)++b) d))) (dH n):=
 x3 (ax id) id (fun _ _=>rfl) a c d b
def Fe{E e:Type}[DecidableEq E] (M:e->ay (ah⊕E) e)
  (d:ak->e)
  (i:∀ l,l≠.ag->M (d l)=dV.dd d (ax id l))
  {n:H}(a:qZ2 n) (f:qZ3 n)
  (c g:H0) (h:qZ1 E):
  let b:=fun acc=>dV.aq (aa n (aS a) (al (aB f)) 0 0 0 0 acc g) h
  Sa (Sc M) (cfg (d (.aA false)) (b c))
   (Y (cfg (d .ag) (b (aS (gT a f)++c)))) (dH n):=
 dV.j5 d h (ax id) M .ag rfl i _ _ rfl
  (xZ a f c g)
end hK
end
section
namespace d2
open Turing Computability
open a7 (aQ ay af)
open bf (cfg)
open dV (aq dd)
open eo (gl acc nY lk nF)
open bJ (al)
open bX (aS aE)
open hF (dz dy)
open jv (dJ eH)
open ch (aB gI)
abbrev ah:=eo.ah
abbrev Old:=eo.ak
abbrev e4:=hK.ak
abbrev ak:=Old⊕e4
abbrev ag:ak:=.inr .ag
abbrev sn:ah:=gl e6.iZ
def iD (a:Old):ak:=
 if a=eo.ag then .inr (.aA false) else .inl a
def PN:(Z 14⊕Z 11)->(Z 20⊕Z 5)
 | .inl i=>.inl (![0,1,2,3,4,5,6,7,12,9,10,11,8,13] i)
 | .inr i=>![.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inl 19,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4] i
def It:(Z 20⊕Z 5)->(Z 14⊕Z 11)
 | .inl i=>![.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inl 12,.inl 9,.inl 10,
  .inl 11,.inl 8,.inl 13,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5] i
 | .inr i=>.inr (![6,7,8,9,10] i)
def aM:(Z 14⊕Z 11) ≃ ah:=
 (⟨PN,It,by decide,by decide⟩:
  (Z 14⊕Z 11) ≃ (Z 20⊕Z 5)).trans eo.pD
def ou (l:e4):ay (Z 14⊕Z 11) e4:=
 dd id (hK.ax id l)
def aj:ak->ay ah ak
 | .inl l=>bW.bd (Sq ah) iD (eo.aj l)
 | .inr l=>bW.bd aM Tg (ou l)
def aC:FinTM2 where
 K:=ah
 k₀:=nY
 k₁:=sn
 Γ _:=aQ
 Λ:=ak
 main:=.inl eo.aC.main
 σ:=Bool
 initialState:=false
 m:=aj
def aa (c:H0) (n a b x y k t:H) (d f e:H0):qZ1 ah:=
 Sb (eo.aa c n a b x y k t d f) sn e
private def aU (a b x y k t:H) (d:H0):qZ1 (Z 11):=
 ![[],[],[],[],af k,af t,af a,af b,af x,af y,d]
lemma kq (c g f:H0) (n a b x y k t:H) (d:H0):
  aq (hK.aa n c g 0 0 0 0 f []) (aU a b x y k t d)∘aM.symm=
   aa c n a b x y k t d g f:=by
  funext p
  rcases p with ((h | i) | j) | e
  · rcases h with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases e <;> rfl
lemma HG (c e:H0) (n a b x y k t:H) (d:H0):
  aa c n a b x y k t d e []=eo.aa c n a b x y k t d e:=by
 unfold aa
 exact SP _ _
private lemma eA (w:H0):
 initList aC w=bW.aG (Sq ah) iD
  (initList eo.aC w):=rfl
def eM{n:H}(a:qZ2 n):qZ2 n:=
 hK.gT a (bV.jS ⟨n,a⟩)
def result (a b:H){n:H}(c:qZ2 n):aC.Cfg:=
 let x:=dz a
 let y:=dy b
 cfg ag (aa (aS c) n a b x y (dJ x y) (eH x y)
  (al (dv.dK c)) (al (bV.iB ⟨n,c⟩)) (aS (eM c)))
def NG{n:H}(c:qZ2 n) (f:qZ3 n)
  (a b x y k t:H) (d:H0):
  let r:=al (aB f)
  let B:=fun acc=>aa (aS c) n a b x y k t d r acc
  Sa aC.step (cfg (Tg (.aA false):ak) (B []))
   (Y (cfg ag (B (aS (hK.gT c f))))) (hK.dH n):=by
 let r:=al (aB f)
 let g:=aS c
 let i:=aS (hK.gT c f)
 let e:=aU a b x y k t d
 have j:=hK.Fe ou id (fun _ _=>rfl)
  c f [] [] e
 have h:=bW.eY aM Tg ou aj .ag rfl (fun _ _=>rfl) _ _ rfl j
 change Sa aC.step
  (cfg (Tg (.aA false):ak) (aq (hK.aa n g r 0 0 0 0 [] []) e∘aM.symm))
  (Y (cfg ag (aq (hK.aa n g r 0 0 0 0 (i++[]) []) e∘aM.symm))) _ at h
 rw [Sj] at h
 dsimp only
 rw [<-kq g r [] n a b x y k t d,<-kq g r i n a b x y k t d]
 exact h
def gR (a b:H){n:H}(c:qZ2 n):=
 eo.gR a b c+hK.dH n
noncomputable def sy (a b:H){n:H}(c:qZ2 n):
  Sa aC.step (initList aC (aE a b c)) (Y (result a b c)) (gR a b c):=by
 have f (l:Old) (hl:l≠eo.ag):
   aj (iD l)=bW.bd (Sq ah) iD (eo.aj l):=by
  simp [iD,hl,aj]
 have e:=bW.eY (Sq ah) iD eo.aj aj
  eo.ag rfl f _ _ rfl (eo.sy a b c)
 let x:=dz a
 let y:=dy b
 let k:=dJ x y
 let t:=eH x y
 let d:=al (dv.dK c)
 let r:=al (bV.iB ⟨n,c⟩)
 rw [eA]
 change Sa aC.step (bW.aG (Sq ah) iD
  (initList eo.aC (aE a b c))) (Y (cfg (Tg (.aA false):ak)
   (eo.aa (aS c) n a b x y k t d r))) _ at e
 rw [<-HG (aS c) r n a b x y k t d] at e
 exact e5.bj e (NG c (bV.jS ⟨n,c⟩) a b x y k t d)
noncomputable def dt (a b:H):qZ6:=
 eo.dt a b+SW 47*(TA+1)^2
lemma lG (a b:H){n:H}(c:qZ2 n):
  gR a b c<=(dt a b).eval (aE a b c).length:=by
 have d:=eo.lG a b c
 have e:=hK.wx (bX.uw a b c)
 simpa only [gR,dt,Tc,TF,Uv,
  TR,TQ,Polynomial.eval_one] using SJ d e
end d2
end
section
namespace oJ
open a7 (aQ af)
open eo (nY lk nF gl acc)
open d2 (ah sn aa result eM)
open e6 (mT mH)
open bJ (al)
open ch (aB)
open bX (aS)
open hF (dz dy)
open jv (dJ eH)
def dT:List ah:=[nY,sn,lk,nF,gl none,
 gl mT,gl mH,acc 0,acc 1,acc 3,acc 4]
lemma Mb (d:H0) (n a b x y k t:H) (f h g:H0)
  (p:ah) (c:p∉dT):aa d n a b x y k t f h g p=[]:=by
  simp only [dT,List.mem_cons,List.not_mem_nil,or_false] at c
  rcases p with ((q|i)|j)|e
  · rcases q with _|(_|i)
    · exact (c (by repeat first | exact Or.inl rfl | apply Vt | rfl)).elim
    · rfl
    · fin_cases i <;> first | rfl | exact (c (by repeat first | exact Or.inl rfl | apply Vt | rfl)).elim
  · fin_cases i <;> first | rfl | exact (c (by repeat first | exact Or.inl rfl | apply Vt | rfl)).elim
  · fin_cases j <;> first | rfl | exact (c (by repeat first | exact Or.inl rfl | apply Vt | rfl)).elim
  · fin_cases e <;> rfl
lemma Mc (a b:H){n:H}(c:qZ2 n) (p:ah) (d:p∉dT):
 (result a b c).stk p=[]:=Mb _ _ _ _ _ _ _ _ _ _ _ p d
def rW (a b:H):H:=
 let x:=dz a
 let y:=dy b
 a+b+x+y+dJ x y+eH x y
lemma Oz (a b:H){n:H}(c:qZ2 n):
 let x:=dz a
 let y:=dy b
 dT.map (result a b c).stk=
  [aS c,aS (eM c),al (aB (bV.jS ⟨n,c⟩)),
   al (dv.dK c),af n,af a,af b,af x,af y,
   af (dJ x y),af (eH x y)]:=rfl
def bD (s:qZ1 ah):=(dT.map fun p=>(s p).length).sum
lemma OV (a b:H){n:H}(c:qZ2 n):
  bD (result a b c).stk<=4*n^2+2*n+rW a b:=by
 have e:=b0.eC (bV.jS ⟨n,c⟩)
 have f:=dv.jZ c
 have d:=Oz a b c
 change ((dT.map (result a b c).stk).map Vr).sum<=_
 rw [d]
 simp only [SG,Vk,Tr,List.sum_nil,bX.rN,
  af,Sn,rW]
 nlinarith
end oJ
end
section
namespace lB
open Turing Computability
open a7 (aQ ay af aL an)
open bf (cfg)
open dw (bC bz aE)
open bJ (a0 al)
open b3 (next bI)
open cy (fK gz gM)
abbrev cx:=H0
abbrev hE:=bC×bC
def en (a:List hE):=aE (a.flatMap fun p=>[p.1,p.2])
def u5 (b:Bool) (p:hE):=if b then p.2 else p.1
def result (a:List hE) (b:Bool):=al (a.map fun p=>(u5 b p).gU)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (h:f^[a] x=y) (j:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,h,j]
def ll{K L:Type}(src dst:K) (a b:L):ay K L:=
 ck.c6 src (an b) fun s=>match s with
  | .bit true=>.push dst (fun _=>aL) (an a)
  | .comma=>.push dst (fun _=>.comma) (an b)
  | _=>an a
lemma nG{K L:Type}[DecidableEq K] (M:L->ay K L){src dst:K}
  (j:src≠dst) (e i:L) (k:M e=ll src dst e i)
  (c:K->cx) (d:bC) (a acc:cx):
  (next (Sc M))^[bz d]
   (Y (cfg e (bI c src dst (dw.a0 d++a) acc)))=
   Y (cfg i (bI c src dst a ((a0 d.gU).reverse++acc))):=by
 let q:=fun (l:L) s t=>Y (cfg l (bI c src dst s t))
 have g (b:Bool) (s t:cx):next (Sc M) (q e (.bit b::s) t)=
   q e s (if b then aL::t else t):=by
  cases b<;>simp [q,next,cfg,Sc,k,ll,ck.c6,Sd,
   an,fK,gz c j,gM c j,aL]
 have h (t:cx):next (Sc M) (q e (.comma::a) t)=q i a (.comma::t):=by
  simp [q,next,cfg,Sc,k,ll,ck.c6,Sd,
   an,fK,gz c j,gM c j]
 have m (n:H) (t:cx):(next (Sc M))^[n+1]
   (q e (SK n (.bit false)++(.comma::a)) t)=q i a (.comma::t):=by
  induction n with
  | zero=>exact h t
  | succ n ih=>rw [Sg,TZ,Se,g];exact ih
 rcases d with⟨u,f⟩
 change (next (Sc M))^[u+f+1] (q e (((af u++SK f (.bit false))++[.comma])++a) acc)=
  q i a ((a0 u).reverse++acc)
 simp only [Sh,SV]
 induction u generalizing acc with
 | zero=>simpa [a0,af,Sh,q] using m f acc
 | succ u ih=>
  rw [show u+1+f+1=(u+f+1)+1 by omega,Se]
  rw [show af (u+1)=aL::af u from Sg,TZ,g]
  have o:(a0 (u+1)).reverse++acc=(a0 u).reverse++(aL::acc):=by
   simp only [a0,af,Tp,List.reverse_replicate,Sh]
   rw [SE,Sh,SV]
  simpa only [ite_true,o] using ih (aL::acc)
inductive aN where | aK | a6 (aP:Bool) | bA (aP:Bool) | ag
 deriving DecidableEq,Fintype
abbrev src:Z 6:=0
abbrev aX:Z 6:=1
def tmp (b:Bool):Z 6:=if b then 3 else 2
def aO (b:Bool):Z 6:=if b then 5 else 4
def wg (b:Bool):aN:=if b then .aK else .a6 true
def wd (b:Bool):aN:=if b then .ag else .bA true
def aj:aN->ay (Z 6) aN
 | .aK=>.pop aX (fun _ s=>s.isSome) (.branch id (an (.a6 false)) (an (.bA false)))
 | .a6 b=>ll src (tmp b) (.a6 b) (wg b)
 | .bA b=>et.bB (tmp b) (aO b) (.bA b) (wd b)
 | .ag=>.halt
def aC:FinTM2 where
 K:=Z 6
 k₀:=src
 k₁:=aO false
 Γ _:=aQ
 Λ:=aN
 main:=.aK
 σ:=Bool
 initialState:=false
 m:=aj
def aa (n:H) (s:cx) (r a:Bool->cx):Z 6->cx:=
 ![s,af n,r false,r true,a false,a true]
private abbrev q (l:aN) (n:H) (s:cx) (r a:Bool->cx):=
 Y (cfg l (aa n s r a))
private abbrev run:=next (Sc aj)
lemma CF (b:Bool) (n:H) (d:bC) (s:cx) (r a:Bool->cx):
  run^[bz d] (q (.a6 b) n (dw.a0 d++s) r a)=
   q (wg b) n s (Sb r b ((a0 d.gU).reverse++r b)) a:=by
 have c (w t):bI (aa n [] r a) src (tmp b) w t=aa n w (Sb r b t) a:=by
  cases b<;>funext i<;>fin_cases i<;>rfl
 have h:=nG aj (src:=src) (dst:=tmp b) (by cases b<;>decide) (.a6 b) (wg b)
  rfl (aa n [] r a) d s (r b)
 rwa [c,c,SP] at h
lemma B5 (b:Bool) (n:H) (s:cx) (r a:Bool->cx):
  run^[(r b).length+1] (q (.bA b) n s r a)=
   q (wd b) n s (Sb r b []) (Sb a b ((r b).reverse++a b)):=by
 have c (w t):bI (aa n s r a) (tmp b) (aO b) w t=
   aa n s (Sb r b w) (Sb a b t):=by
  cases b<;>funext i<;>fin_cases i<;>rfl
 have h:=et.ks aj (src:=tmp b) (dst:=aO b) (by cases b<;>decide)
  (.bA b) (wd b) rfl (aa n s r a) (r b) (a b)
 rwa [c,c,SP,SP] at h
def cQ:List hE->H
 | []=>1
 | p::ps=>1+bz p.1+bz p.2+cQ ps
private lemma aK (n:H) (s:cx) (r b:Bool->cx):
  run (q .aK n s r b)=q (if n=0 then .bA false else .a6 false) (n-1) s r b:=by
 let a:=fun _:Unit=>aa 0 s r b
 have c (i):d1.aq aX a i ()=aa i s r b:=by
  funext k;fin_cases k<;>rfl
 cases n with
 | zero=>
  have h:=d1.os aj aX .aK (.a6 false) (.bA false) rfl a ()
  rwa [c] at h
 | succ n=>
  have h:=d1.ma aj aX .aK (.a6 false) (.bA false) rfl a n ()
  rwa [c,c] at h
private lemma aF (d:List hE) (a:cx) (r c:Bool->cx):
  run^[cQ d] (q .aK d.length (en d++a) r c)=
   q (.bA false) 0 a (fun b=>(result d b).reverse++r b) c:=by
 induction d generalizing r with
 | nil=>
  exact aK 0 a r c
 | cons p d ih=>
  let t:=en d++a
  let l:=dw.a0 p.2++t
  let s:=dw.a0 p.1++l
  let v:=Sb r false ((a0 p.1.gU).reverse++r false)
  let w:=Sb v true ((a0 p.2.gU).reverse++v true)
  have g:run^[1] (q .aK (d.length+1) s r c)=q (.a6 false) d.length s r c:=
   aK (d.length+1) s r c
  have h:=CF false d.length p.1 l r c
  have i:=CF true d.length p.2 t v c
  have e:=a4 (a4 (a4 g h) i) (ih w)
  have aY:en (p::d)++a=s:=by simp [en,aE,s,l,t,Sh]
  have f:(fun b=>(result d b).reverse++w b)=(fun b=>(result (p::d) b).reverse++r b):=by
   funext b;cases b<;>simp [result,w,v,u5,Tp,Sh]
  simpa only [cQ,Sl,aY,f] using e
def ba (a:List hE):=cQ a+((result a false).length+1)+((result a true).length+1)
lemma Gs (d:List hE) (a:cx) (c:Bool->cx):
  run^[ba d] (q .aK d.length (en d++a) (fun _=>[]) c)=
   q .ag 0 a (fun _=>[]) (fun b=>result d b++c b):=by
 let r (b:Bool):=(result d b).reverse
 let y:=Sb c false (result d false++c false)
 have h:=aF d a (fun _=>[]) c
 simp only [Sj] at h
 have v:=B5 false 0 a r c
 have w:=B5 true 0 a (Sb r false []) y
 simp only [r,SL,SN] at v
 simp only [Ss (show true≠false by decide),r,SL,SN] at w
 have f:=a4 (a4 h v) w
 have e:Sb (Sb r false []) true []=fun _=>[]:=by funext b;cases b<;>rfl
 have g:Sb y true (result d true++y true)=fun b=>result d b++c b:=by
  funext b;cases b<;>rfl
 rwa [e,g] at f
def Gt (d:List hE) (a:cx) (c:Bool->cx):
  Sa aC.step (cfg .aK (aa d.length (en d++a) (fun _=>[]) c))
   (Y (cfg .ag (aa 0 a (fun _=>[]) (fun b=>result d b++c b)))) (ba d):=
 ⟨⟨_,Gs d a c⟩,le_rfl⟩
lemma Hw (p:hE) (a:List hE):
  ba (p::a)=ba a+(1+bz p.1+bz p.2)+(p.1.gU+1)+(p.2.gU+1):=by
 simp only [ba,cQ,result,SG,bJ.jk,
  Su,bJ.k5,u5,SC,ite_false,ite_true]
 omega
lemma d4 (a:List hE) (n k:H) (c:∀ p∈a,bz p.1≤n∧bz p.2≤k):
  ba a<=(2*(n+k)+1)*a.length+3:=by
 induction a with
 | nil=>simp [ba,cQ,result]
 | cons p a ih=>
  obtain⟨hv,hl⟩:=c p Ub
  have b:=ih (fun x hx=>c x (TM _ hx))
  rw [Hw,Sl,Nat.mul_succ]
  unfold bz at hv hl ⊢
  omega
def q0{n:H}(v:Z n):bC:=⟨v,n-(v+1:H)⟩
def dM{n k:H}(w:qZ4 n k):List hE:=
 w.map fun p=>(q0 p.1,q0 p.2)
lemma Hk{n:H}(v:Z n):bz (q0 v)=n:=by
 simp only [bz,q0]
 omega
lemma Ch{n k:H}(w:qZ4 n k):
  result (dM w) false=al (w.map fun p=>p.1.val)∧
  result (dM w) true=al (w.map fun p=>p.2.val):=by
 simp [result,dM,u5,q0,Td,SI]
lemma Mg{n k:H}(w:qZ4 n k):
  ba (dM w)<=(2*(n+k)+1)*w.length+3:=by
 have h:=d4 (dM w) n k (by
  intro p hp
  obtain⟨z,_,rfl⟩:=List.mem_map.mp hp
  simp [Hk])
 simpa [dM] using h
lemma Pj (b a:List hE):en (b++a)=en b++en a:=by
 simp [en,aE]
lemma Mh{n k:H}(w:qZ4 n k) (d:H):
  en (dM w)=en (dM (w.take d))++en (dM (w.drop d)):=by
 rw [<-Pj]
 exact congrArg en (by simp [dM])
def r6{n k:H}(w:qZ4 n k) (d:H) (g:d<=w.length)
  (a:cx) (c:Bool->cx):
  Sa aC.step (cfg .aK (aa d (en (dM w)++a) (fun _=>[]) c))
   (Y (cfg .ag (aa 0 (en (dM (w.drop d))++a) (fun _=>[]) (fun b=>
    al ((w.take d).map fun p=>if b then p.2.val else p.1.val)++c b))))
   ((2*(n+k)+1)*d+3):=by
 have e:(w.take d).length=d:=by simp [UK,UR g]
 have f (b:Bool):result (dM (w.take d)) b=
   al ((w.take d).map fun p=>if b then p.2.val else p.1.val):=by
  cases b
  · exact (Ch _).1
  · exact (Ch _).2
 have h:=Gt (dM (w.take d)) (en (dM (w.drop d))++a) c
 rw [<-Sh,<-Mh] at h
 simp only [show (dM (w.take d)).length=d by simp only [dM,Th,e],f] at h
 exact⟨h.toEvalsTo,h.steps_le_m.trans (by simpa only [e] using Mg (w.take d))⟩
end lB
end
section
namespace nk
open Turing
open bf (cfg)
open bJ (al)
open e7 (cF)
open lB (aN cx aa aj)
def vy{K L:Type}(c:K) (b a:L):a7.ay K L:=
 .peek c (fun _ s=>s.isSome) (.branch id (a7.an a) (a7.an b))
lemma DH{K L:Type}[DecidableEq K] (M:L->a7.ay K L)
  (e:K) (d b c:L) (f:M d=vy e b c)
  (n:H) (a:K->cx) (g:a e=a7.af n):
  Sc M (cfg d a)=Y (cfg (if n=0 then b else c) a):=by
 cases n<;>simp [Sc,cfg,f,vy,Sd,g,a7.af,
  Sg,a7.an]
lemma HI (a:qZ2 0) (b:qZ3 0):
  al (ch.aB b)=[]∧ea.cost a b=0:=by
 simp [ch.aB,ea.cost]
def Ff{K L:Type}[DecidableEq K] (f:Z 6 ↪ K) (e:aN->L)
  (M:L->a7.ay K L)
  (g:∀ l,l≠.ag->M (e l)=cm.bd f e (aj l))
  {n k:H}(w:cF n k) (d:H) (q:d<=w.length) (a:cx) (c:Bool->cx)
  (x y:K->cx)
  (m:∀ i,x (f i)=aa d (dw.aE (fp.dM w)++a)
   (fun _=>[]) c i)
  (h:∀ i,y (f i)=aa 0 (dw.aE (fp.dM (w.drop d))++a)
   (fun _=>[]) (fun b=>al ((w.take d).map fun p=>if b then p.2.val else p.1.val)++c b) i)
  (o:∀ j,(∀ i,f i≠j)->y j=x j):
  Sa (Sc M) (cfg (e .aK) x) (Y (cfg (e .ag) y)) ((2*(n+k)+1)*d+3):=
 cm.run f e aj M .aK .ag rfl g false false _ _ x y m h o
  (lB.r6 w d q a c)
end nk
end
section
namespace fm
open Computability Turing
open a7 (aQ ay af)
open bf (AddPorts c1 cfg)
open b3 (next)
inductive bb where
 | aD | bZ | cM | dG | eG | tmp | aU
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aD,.bZ,.cM,.dG,.eG,.tmp,.aU}
 complete s:=by cases s<;>simp
abbrev ah (m:H):=bb⊕Z m
abbrev bO{m:H}(s:bb):ah m:=.inl s
def ek (m:H):c1 (ah m) where
 src:=bO .bZ
 dst:=bO .dG
 tmp:=bO .tmp
 ee:=bO .cM
 aU:=bO .aU
 sd:=by simp
 ts:=by simp
 td:=by simp
 l8:=by simp
 js:=by simp
 jm:=by simp
def q4:Z 4 ↪ bb:=⟨![.dG,.aD,.tmp,.eG],by decide⟩
def jK (m:H):=q4.trans (SR:bb ↪ ah m)
inductive ak where
 | jU | add | aR | aJ | ez (pc:ga.ak) | clear | ag
 deriving DecidableEq,Fintype
def w2:ga.ak->ak
 | .ag=>.clear
 | q=>.ez q
def aj (m:H):ak->ay (ah m) ak
 | .jU=>bf.ig (ek m) .add .aJ
 | .add=>bf.cJ (ek m).toAddPorts .add .aR
 | .aR=>cy.bB (bO .tmp) (bO .bZ) .aR .jU
 | .aJ=>cy.bB (bO .aU) (bO .cM) .aJ (.ez .ao)
 | .ez q=>ga.fX (jK m) w2 q
 | .clear=>a9.bR (bO .dG) .clear .ag
 | .ag=>.halt
def aa{m:H}(n k v x q:H) (a:qZ1 (Z m)):qZ1 (ah m)
 | .inl .aD=>af n
 | .inl .bZ=>af k
 | .inl .cM=>af v
 | .inl .dG=>af x
 | .inl .eG=>af q
 | .inl .tmp | .inl .aU=>[]
 | .inr j=>a j
def ba (n k v:H):=
 v*(2*k+4)+2+ga.c5 (v*k) n+(v*k%n+1)
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
variable{m:H}(ai:qZ1 (Z m))
lemma EN (n k v:H):
  (next (Sc (aj m)))^[ba n k v] (Y (cfg ak.jU (aa n k v 0 0 ai)))=
   Y (cfg .ag (aa n k v 0 (k*v/n) ai)):=by
 let a:=aa n k v 0 0 ai
 have d (x:H):(ek m).aq a (af k) (af x) [] (af v) []=aa n k v x 0 ai:=by (funext j;rcases j with slot | j<;>first | (cases slot<;>rfl) | rfl)
 have h₁:=bf.n1 (aj m) (ek m) .jU .add .aR .aJ
  (.ez .ao) rfl rfl rfl rfl a k v 0
 rw [Si,d,d] at h₁
 have c (x q:H):ga.a5 (jK m) a x n 0 q=aa n k v x q ai:=by (funext j;rcases j with slot | j<;>first | (cases slot<;>rfl) | rfl)
 have e:ga.cI (aj m) (jK m) w2:=by
  intro f hn;cases f<;>first | rfl | contradiction
 have h₂:=ga.AF (aj m) (jK m) w2 e a (v*k) n 0
 rw [Si,c,c] at h₂
 let b:=v*k%n
 let q:=v*k/n
 have h₃:=a9.da (aj m) (bO .dG) .clear .ag rfl (aa n k v b q ai)
 have g:Sb (aa n k v b q ai) (bO .dG) []=aa n k v 0 q ai:=by (funext j;rcases j with slot | j<;>first | (cases slot<;>rfl) | rfl)
 have h:(aa n k v b q ai (bO .dG)).length=b:=by simp [aa,af]
 rw [h,g] at h₃
 rw [Ue k v]
 exact a4 (a4 h₁ h₂) h₃
lemma d4 (n k v:H):ba n k v<=11*v*k+4*v+6:=by
 have a:=ga.h8 (v*k) n
 have b:=Nat.mod_le (v*k) n
 unfold ba
 nlinarith
end fm
end
section
namespace hH
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cfg)
open bJ (a0 al)
open b3 (next)
abbrev ah (m:H):=fm.ah (m+5)
abbrev p{m:H}(x:fm.bb):ah m:=.inl x
abbrev aux{m:H}(j:Z 5):ah m:=.inr (Fin.castLE (by omega) j)
abbrev Ql{m:H}:ah m:=aux 0
def aO{m:H}(f:Bool):ah m:=if f then aux 2 else aux 1
def bD{m:H}(f:Bool):ah m:=if f then aux 4 else aux 3
def jP (m:H):AddPorts (ah m):=⟨p .aD,p .cM,p .tmp,by simp,by simp,by simp⟩
def wM (m:H):AddPorts (ah m):=⟨p .eG,Ql,p .tmp,by simp,by simp,by simp⟩
def ov (m:H) (f:Bool):AddPorts (ah m):=
 ⟨p .cM,aO f,p .tmp,by cases f<;>simp [aO],by simp,by cases f<;>simp [aO]⟩
inductive ak where
 | ao | c4 | i5 | cK (pc:fm.ak)
 | compare | aJ (o:Ordering) | clear (o:Ordering)
 | gl (f:Bool) | nI (f:Bool) | tW (f:Bool) | ag
 deriving DecidableEq,Fintype
def tv:fm.ak->ak | .ag=>.compare | pc=>.cK pc
def dT:Ordering->ak | .lt=>.i5 | .eq=>.gl false | .gt=>.gl true
def aj (m:H):ak->ay (ah m) ak
 | .ao=>bf.cJ (jP m) .ao .c4
 | .c4=>cy.bB (p .tmp) (p .aD) .c4 .i5
 | .i5=>.pop (p .cM) (fun _ s=>s.isSome) (.branch id (an (.cK .jU)) (an .ag))
 | .cK pc=>bW.bd (Sq _) tv (fm.aj (m+5) pc)
 | .compare=>d3.eT (wM m) .compare .aJ
 | .aJ o=>d3.eW (wM m) (.aJ o) (.clear o)
 | .clear o=>a9.bR (p .eG) (.clear o) (dT o)
 | .gl f=>.push (aO f) (fun _=>.comma) (.push (bD f) (fun _=>aL) (an (.nI f)))
 | .nI f=>ck.dB (ov m f) (.nI f) (.tW f)
 | .tW f=>ck.dW (ov m f) (.tW f) .i5
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=p .aD
 k₁:=aO false
 Γ _:=aQ
 Λ:=ak
 main:=.ao
 σ:=Bool
 initialState:=false
 m:=aj m
structure Input (m:H) where
 n:H
 k:H
 j:H
 ext:qZ1 (Z m)
structure Out where
 bw:H0:=[]
 fw:H0:=[]
 bc:H:=0
 fc:H:=0
def ai{m:H}(i:Input m) (o:Out):Z (m+5)->H0:=
 Uh (af i.j) (Uh o.bw (Uh o.fw (Uh (af o.bc) (Uh (af o.fc) i.ext))))
def aa{m:H}(i:Input m) (o:Out) (v b:H):=fm.aa i.n i.k v 0 b (ai i o)
def ey{m:H}(a:ak) (i:Input m) (o:Out) (v b:H):=cfg a (aa i o v b)
def pN:Bool->Out->Out
 | false,o=>{o with bw:=.comma::o.bw,bc:=o.bc+1}
 | true,o=>{o with fw:=.comma::o.fw,fc:=o.fc+1}
def sb:Bool->H0->Out->Out
 | false,w,o=>{o with bw:=w}
 | true,w,o=>{o with fw:=w}
def rn (f:Bool) (o:Out):=if f then o.fw else o.bw
def il (b a:qZ5) (o:Out):Out:=
 ⟨al b++o.bw,al a++o.fw,o.bc+b.length,o.fc+a.length⟩
def aK (n k j v:H):=compare (k*v/n) j
def iW (o:Ordering) (v:H) (a8:Out):=
 match o with | .lt=>a8 | .eq=>il [v] [] a8 | .gt=>il [] [v] a8
def row (n k j a:H) (o:Ordering):=(Sx a).filter (fun v=>decide (aK n k j v=o))
def qb (v:H):Ordering->H | .lt=>0 | _=>2*v+3
def lT (n k j v:H):=1+fm.ba n k v+(2*min (k*v/n) j+2)+
 (k*v/n+1)+qb v (aK n k j v)
def cQ (n k j a:H):=((Sx a).map (lT n k j)).sum+1
def ba (n k j:H):=2*n+2+cQ n k j n
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
variable{m:H}(i:Input m)
private lemma wQ (o:Out):(next (Sc (aj m)))^[2*i.n+2]
    (Y (ey .ao i o 0 0)) = Y (ey .i5 i o i.n 0) := by
  have c (a : H) : (jP m).aq (aa i o 0 0) (af i.n) (af a) [] = aa i o a 0 := by
    (funext u; rcases u with slot | j
     · cases slot <;> rfl
     · iterate 5 (refine Uh ?_ (fun j => ?_) j; rfl)
       rfl)
  have h := bf.hY (aj m) (jP m) .ao .c4 .i5 rfl rfl
    (aa i o 0 0) i.n
  have b : (jP m).aq (aa i o 0 0) (af i.n) [] [] = aa i o 0 0 := c 0
  rw [b,c] at h
  exact h
lemma IW (o:Out) (v:H):(next (Sc (aj m)))^[1]
  (Y (ey .i5 i o (v+1) 0))=Y (ey (.cK .jU) i o v 0):=by
  have fr : Sb              (aa   i o (v+1) 0) (p .cM)     (af    v) = aa   i o v 0 := by (funext u; rcases u with slot | j
                                                                                           · cases slot <;> rfl
                                                                                           · iterate 5 (refine Uh        ?_ (fun j => ?_) j; rfl)
                                                                                             rfl)
  simpa only [ey,next,cfg,Sc,aj,Sd,an,SO,Tn,
  aa,fm.aa,af,Sg,List.head?_cons,List.tail_cons,Option.isSome_some,id_eq,cond_true]
  using congrArg (fun b=>Y (cfg (ak.cK .jU) b)) fr
lemma E0 (o:Out) (v:H):(next (Sc (aj m)))^[fm.ba i.n i.k v]
  (Y (ey (.cK .jU) i o v 0))=Y (ey .compare i o v (i.k*v/i.n)):=by
 have c (pc:fm.ak) (hn:pc≠.ag):
   aj m (tv pc)=bW.bd (Sq _) tv (fm.aj (m+5) pc):=by
  cases pc<;>first | rfl | contradiction
 let source:Sa (Sc (fm.aj (m+5)))
   (cfg fm.ak.jU (aa i o v 0)) (Y (cfg .ag (aa i o v (i.k*v/i.n))))
   (fm.ba i.n i.k v):=
  ⟨⟨_,fm.EN (ai i o) i.n i.k v⟩,le_rfl⟩
 let a:=bW.eY (Sq _) tv (fm.aj (m+5))
  (aj m) .ag rfl c _ _ rfl source
 have b:a.steps=fm.ba i.n i.k v:=rfl
 have h:=a.evals_in_steps
 rw [b] at h
 exact h
lemma Gk (o:Out) (v b:H):(next (Sc (aj m)))^[2*min b i.j+2]
  (Y (ey .compare i o v b))=Y (ey (.clear (compare b i.j)) i o v b):=
 d3.g2 (aj m) (wM m) .compare .aJ .clear rfl (fun _=>rfl)
  (aa i o v b) b i.j rfl rfl rfl
lemma F4 (o:Out) (v b:H) (c:Ordering):(next (Sc (aj m)))^[b+1]
  (Y (ey (.clear c) i o v b))=Y (ey (dT c) i o v 0):=by
  have fr : Sb              (aa   i o v b) (p .eG)       [] = aa   i o v 0 := by (funext u; rcases u with slot | j
                                                                                  · cases slot <;> rfl
                                                                                  · iterate 5 (refine Uh        ?_ (fun j => ?_) j; rfl)
                                                                                    rfl)
  have h := a9.da                                 (aj      m) (p .eG)       (.clear c) (dT       c) rfl (aa   i o v b)
  rw [fr,show (aa   i o v b (p .eG)).length       = b by simp [aa,fm.aa,af]]                                 at h
  exact h
lemma Bm (o:Out) (v:H) (f:Bool):(next (Sc (aj m)))^[1]
    (Y (ey (.gl f) i o v 0)) = Y (ey (.nI f) i (pN f o) v 0) := by
  let a := aa i o v 0
  have c : bD (m:=m) f ≠ aO f := by cases f <;> simp [bD,aO,aux,Vs]
  have d : Sb (Sb a (aO f) (.comma::a (aO f))) (bD f)
      (aL::a (bD f)) = aa i (pN f o) v 0 := by
    cases f <;> (funext u; rcases u with slot | j
                 · cases slot <;> rfl
                 · iterate 5 (refine Uh ?_ (fun j => ?_) j; rfl)
                   rfl)
  simpa only [ey,cfg,next,Sc,aj,Sd,an,SO,Tn,
    Ss c,a] using congrArg (fun b => Y (cfg (ak.nI f) b)) d
private lemma y5 (o:Out) (v:H) (f:Bool):(next (Sc (aj m)))^[2*v+2]
    (Y (ey (.nI f) i o v 0)) = Y (ey .i5 i (sb f (af v++rn f o) o) v 0) := by
  have a (w : H0) : (ov m f).aq (aa i o v 0) (af v) w [] = aa i (sb f w o) v 0 := by
    cases f <;> (funext u; rcases u with slot | j
                 · cases slot <;> rfl
                 · iterate 5 (refine Uh ?_ (fun j => ?_) j; rfl)
                   rfl)
  have b : sb f (rn f o) o = o := by cases f <;> rfl
  have h := ck.eI (aj m) (ov m f) (.nI f) (.tW f) .i5 rfl rfl
    (aa i o v 0) (af v) (rn f o)
  rw [a,a,b,show (af v).length=v by simp [af]] at h
  exact h
private lemma q8 (o:Out) (v:H) (c:Ordering):
  (next (Sc (aj m)))^[qb v c] (Y (ey (dT c) i o v 0))=
   Y (ey .i5 i (iW c v o) v 0):=by
 cases c with
 | lt=>rfl
 | eq=>
  have h:=a4 (Bm i o v false) (y5 i (pN false o) v false)
  simpa [qb,dT,iW,il,pN,sb,rn,a0,Sh,Sk 1] using h
 | gt=>
  have h:=a4 (Bm i o v true) (y5 i (pN true o) v true)
  simpa [qb,dT,iW,il,pN,sb,rn,a0,Sh,Sk 1] using h
lemma KE (o:Out) (v:H):(next (Sc (aj m)))^[lT i.n i.k i.j v]
  (Y (ey .i5 i o (v+1) 0))=
   Y (ey .i5 i (iW (aK i.n i.k i.j v) v o) v 0):=
 a4 (a4 (a4 (a4 (IW i o v) (E0 i o v)) (Gk i o v _))
  (F4 i o v _ _)) (q8 i o v _)
lemma CV (n k j v:H) (o:Ordering):
  row n k j (v+1) o=row n k j v o++(if aK n k j v=o then [v] else []):=by
 by_cases h:aK n k j v=o<;>simp [row,Tj,h]
lemma MO (a b c d:qZ5) (o:Out):
  il (a++c) (b++d) o=il a b (il c d o):=by
 simp [il,Sh,Sk,TC]
lemma kH (v:H) (o:Out):
  (next (Sc (aj m)))^[cQ i.n i.k i.j v] (Y (ey .i5 i o v 0))=
   Y (ey .ag i (il (row i.n i.k i.j v .eq) (row i.n i.k i.j v .gt) o) 0 0):=by
 induction v generalizing o with
  | zero =>
    have fr : Sb              (aa   i o 0 0) (p .cM)     [] = aa   i o 0 0 := by (funext u; rcases u with slot | j
                                                                                  · cases slot <;> rfl
                                                                                  · iterate 5 (refine Uh        ?_ (fun j => ?_) j; rfl)
                                                                                    rfl)
    simp [row,cQ,il,ey,cfg,next,Sc,aj,Sd,an,aa,fm.aa,af]
  | succ v ih =>
    have h := a4    (KE         i o v) (ih (iW           (aK   i.n i.k i.j v) v o))
    have sJ   : cQ       i.n i.k i.j (v+1) = lT       i.n i.k i.j v+cQ       i.n i.k i.j v := by
      simp [cQ,Tj,SH,Sk]
    rw [sJ,CV,CV,MO]
    cases eq : aK   i.n i.k i.j v <;> simpa [eq,iW,il]                using h
lemma KV (o:Out):
  (next (Sc (aj m)))^[ba i.n i.k i.j] (Y (ey .ao i o 0 0))=
   Y (ey .ag i (il (row i.n i.k i.j i.n .eq) (row i.n i.k i.j i.n .gt) o) 0 0):=
 a4 (wQ i o) (kH i i.n o)
def kv (n k j:H):=12*n*k+6*n+2*j+13
def bF (n k j:H):=2*n+3+n*kv n k j
lemma KD (n k j v:H) (b:v<=n):lT n k j v<=kv n k j:=by
 have c:=So k b
 have h:=fm.d4 n k v
 have q:=Vj (k*v) n
 have a:=Nat.min_le_right (k*v/n) j
 have w:qb v (aK n k j v)<=2*v+3:=by cases aK n k j v<;>simp [qb]
 unfold lT kv
 nlinarith
lemma d4 (n k j:H):ba n k j<=bF n k j:=by
 have a (v:H) (hv:v<=n):cQ n k j v<=v*kv n k j+1:=by
  induction v with
  | zero=>simp [cQ]
  | succ v ih=>
   have b:=ih (by omega)
   have c:=KD n k j v (by omega)
   simp only [cQ,Tj,TO,UU,Vm,List.sum_singleton,
    SF] at b ⊢
   omega
 have h:=a n le_rfl
 unfold ba bF;omega
def KW (o:Out):Sa (aC m).step (ey .ao i o 0 0)
  (Y (ey .ag i (il (row i.n i.k i.j i.n .eq) (row i.n i.k i.j i.n .gt) o) 0 0)) (bF i.n i.k i.j):=
 ⟨⟨_,KV i o⟩,d4 i.n i.k i.j⟩
end hH
end
section
namespace oH
open Computability Turing
open hH (row aK Input Out aa il bF ah ak aj)
open jw (eO)
open f7 (cR bL)
open a7 (aQ ay)
open bf (cfg)
lemma AX (n:H):(Sr n).map Uz=Sx n:=by
 apply Tm<;>simp
lemma Hs {k : H} (j : Z k) :
    (Sr k).drop (j.val+1) = (Sr k).filter (fun b => decide (j<b)) := by
  have a := List.drop_sublist (j.val+1) (Sr k)
  apply List.Perm.eq_of_pairwise' (List.Pairwise.sublist a (Uo k))
    ((Uo k).filter _)
  apply (List.perm_ext_iff_of_nodup (a.nodup (TW k)) ((TW k).filter _)).mpr
  intro b
  simp only [List.mem_filter,TP,true_and,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨u,c,he⟩ := List.getElem_of_mem h
    rw [List.getElem_drop] at he
    have d := congrArg Uz he
    simp only [UJ,Fin.val_cast] at d
    change j.val < b.val
    omega
  · intro h
    change j.val < b.val at h
    let u := b.val-(j.val+1)
    have c : u < ((Sr k).drop (j.val+1)).length := by
      simp [u]; omega
    apply List.mem_of_getElem (i:=u) (h:=c)
    apply Ty
    simp [List.getElem_drop,u]; omega
lemma Ia{n k:H}(a:0<k) (j:Z k) (e:List (Z k)):
  ((e.map (cR n a)).flatten.filter (fun v=>decide (j<eO a v)))=
  ((e.filter (fun r=>decide (j<r))).map (cR n a)).flatten:=by
 induction e with
 | nil=>rfl
  | cons b bs ih =>
    by_cases h : j<b
    · have d : (cR n a b).filter (fun v => decide (j < eO a v)) = cR n a b := by
        apply List.filter_eq_self.mpr
        intro v hv; simp [(f7.pF a b v).mp hv,h]
      simp [h,d,ih]
    · have c : (cR n a b).filter (fun v => decide (j < eO a v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv; simp [(f7.pF a b v).mp hv,h]
      simp [h,c,ih]
def db{k:H}(n:H) (a:0<k) (j:Z k):=((bL n a).drop (j.val+1)).flatten
lemma Iy{k:H}(n:H) (a:0<k) (j:Z k):
  db n a j=(Sr n).filter (fun v=>decide (j<eO a v)):=by
 rw [<-f7.xe n a]
 unfold db bL
 rw [<-List.map_drop,Hs,Ia]
lemma EC{k:H}(n:H) (a:0<k) (j:Z k):
  row n k j n .eq=(cR n a j).map Uz:=by
 rw [row,<-AX,List.filter_map]
 congr 1
 apply List.filter_congr
 intro v _
 change decide (compare (k*v.val/n) j.val=.eq)=decide (eO a v=j)
 simp only [compare_eq_iff_eq,Vs]
 rfl
lemma Iz{k:H}(n:H) (a:0<k) (j:Z k):
  row n k j n .gt=(db n a j).map Uz:=by
 rw [row,<-AX,List.filter_map,Iy]
 congr 1
 apply List.filter_congr
 intro v _
 change decide (compare (k*v.val/n) j.val=.gt)=decide (j<eO a v)
 simp only [compare_gt_iff_gt,TB]
 rfl
end oH
end
section
namespace gH
open Turing Computability
open a7 (aQ ay aL af an)
open bf (AddPorts cfg)
open d3 (g2 eT eW)
open bX (aS)
open b3 (next)
abbrev bb:=b5.bb
abbrev ah (m:H):=b5.ah (m+3)
abbrev vE:=b5.ak
def ix (m:H):Z 3 ↪ Z (m+3):=Vd (by omega)
inductive ak where
 | iJ | vv (o:Ordering) | bQ (rM:Bool) | uq (rM:Bool) (o:Ordering)
 | cD (reverse:Bool) (pc:vE) | cW | ag
 deriving DecidableEq,Fintype
def y1 (m:H):AddPorts (ah m) where
 src:=.inl .row
 dst:=.inl .cz
 tmp:=.inl .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def nV (m:H):AddPorts (ah m) where
 src:=.inr (ix m 0)
 dst:=.inr (ix m 1)
 tmp:=.inl .cV
 sd:=by simp
 ts:=by simp
 td:=by simp
def qy (o:Ordering):ak:=
 if o=.eq then .ag else .bQ (decide (o=.lt))
def yp (a:Bool) (o:Ordering):Bool:=
 decide (o=.lt∨o=.eq∧a=true)
def zM (a:Bool) (o:Ordering):ak:=.cD (yp a o) .aA
def ta (a:Bool):vE->ak
 | .ag=>.cW
 | pc=>.cD a pc
def Ce:bb->bb
 | .row=>.cz | .cz=>.row | s=>s
def Pq:bb ≃ bb:=⟨Ce,Ce,by decide,by decide⟩
def aM (m:H) (a:Bool):ah m ≃ ah m:=
 if a then Pq.sumCongr (Sq _) else Sq _
def aj (m:H):ak->ay (ah m) ak
 | .iJ=>eT (y1 m) .iJ .vv
 | .vv o=>eW (y1 m) (.vv o) (qy o)
 | .bQ l=>eT (nV m) (.bQ l) (.uq l)
 | .uq l o=>eW (nV m) (.uq l o) (zM l o)
 | .cD rev s=>bW.bd (aM m rev) (ta rev)
  (b5.aj (m+3) s)
 | .cW=>.pop (.inl .aO) (fun _ s=>decide (s=Y (.bit true)))
  (.branch id (.push (.inr (ix m 2)) (fun _=>aL) (an .ag)) (an .ag))
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .bm
 k₁:=.inr (ix m 2)
 Γ _:=aQ
 Λ:=ak
 main:=.iJ
 σ:=Bool
 initialState:=false
 m:=aj m
def ai{m:H}(a b acc:H) (c:Z (m+3)->H0) (i:Z (m+3)):=
 if i=ix m 2 then af acc else if i=ix m 0 then af a else if i=ix m 1 then af b else c i
def aa{m:H}(f u v a b acc:H) (d e:H0) (c:Z (m+3)->H0):=
 b5.aa f u v 0 d e (ai a b acc c)
lemma L0{m}(d:Bool) (w u v a b c:H) (f g:H0) (e:Z (m+3)->H0):
  b5.aa w (if d then v else u) (if d then u else v) 0 f g (ai a b c e)∘
   (aM m d).symm=aa w u v a b c f g e:=by
 cases d<;>funext i<;>rcases i with s | j
 · cases s<;>rfl
 · rfl
 · cases s<;>rfl
 · rfl
private lemma wb{m n}(d:Bool) (i:qZ2 n) (u v:Z n) (a b c:H)
  (j:H0) (g:Z (m+3)->H0):
  let e:=if d then v else u
  let f:=if d then u else v
  (next (Sc (aj m)))^[5*(e.val*n+f.val)+4*e.val+7]
   (Y (cfg (.cD d .aA) (aa n u v a b c (aS i) j g)))=
   Y (cfg .cW (aa n u v a b c (aS i) (.bit (i e f)::j) g)):=by
 dsimp only
 let e:=if d then v else u
 let f:=if d then u else v
 have p (l:vE) (h:l≠.ag):aj m (ta d l)=
   bW.bd (aM m d) (ta d) (b5.aj (m+3) l):=by
  cases l<;>first | rfl | contradiction
 let h:=bW.eY (aM m d) (ta d)
  (b5.aj (m+3)) (aj m) .ag rfl p _ _ rfl
  (b5.kU i e f j (ai a b c g))
 have k:=h.evals_in_steps
 change (next (Sc (aj m)))^[5*(e.val*n+f.val)+4*e.val+7] (Y (cfg (.cD d .aA)
  (b5.aa n e f 0 (aS i) j (ai a b c g)∘(aM m d).symm)))=
  Y (cfg .cW (b5.aa n e f 0 (aS i) (.bit (i e f)::j)
   (ai a b c g)∘(aM m d).symm)) at k
 have o:e.val=if d then v.val else u.val:=by cases d<;>rfl
 have q:f.val=if d then u.val else v.val:=by cases d<;>rfl
 simp only [o,q,L0] at k
 cases d<;>simpa [e,f] using k
lemma cW{m}(n u v a b c:H) (g f:H0) (d:Z (m+3)->H0) (e:Bool):
  next (Sc (aj m)) (Y (cfg .cW (aa n u v a b c g (.bit e::f) d)))=
    Y (cfg .ag (aa n u v a b (c+e.toNat) g f d)) := by
  have l : aa n u v a b c g (.bit e::f) d (.inl .aO) = .bit e::f := rfl
  have k : Sb (aa n u v a b c g (.bit e::f) d) (.inl .aO) f = aa n u v a b c g f d := by
    funext i; rcases i with s | j
    · cases s <;> rfl
    · rfl
  have acc : aa n u v a b c g (.bit e::f) d (.inr (ix m 2)) = af c := by simp [aa, b5.aa, ai]
  have h : Sb (aa n u v a b c g f d) (.inr (ix m 2)) (aL::af c) =
      aa n u v a b (c+1) g f d := by
    funext i
    rcases i with s | j
    · cases s <;> rfl
    · by_cases o : j = ix m 2
      · subst j; simp [aa, b5.aa, ai, af, Sg]
      · rw [Ss (by simpa using o)]
        simp [aa, b5.aa, ai, o]
  cases e <;> simp [next,cfg,Sc,aj,Sd,an,l,k,acc,h]
def dg (u v a b:H):=yp (decide (u<v)) (compare a b)
lemma NW (u v a b:H):dg u v a b=decide (a<b∨a=b∧u<v):=by
 simp [dg,yp,Tq]
lemma Hv{n}(c:qZ2 n) (u v:Z n) (a b:H) (d:u≠v):
  (c (if dg u v a b then v else u) (if dg u v a b then u else v)).toNat=
   dQ.ft c (u,a) (v,b):=by
  rw [NW]
  by_cases h : a<b ∨ a=b ∧ u.val<v.val
  · simp only [dQ.ft,d,if_false,TB,h,if_true,decide_true]
    cases c v u <;> rfl
  · simp only [dQ.ft,d,if_false,TB,h,decide_false,SC]
    cases c u v <;> rfl
def ba (n u v a b:H):=
 2*min u v+2+if u=v then 0 else
  let c:=dg u v a b
  let r:=if c then v else u
  let s:=if c then u else v
  2*min a b+2+(5*(r*n+s)+4*r+7)+1
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
lemma pJ{m n}(d:qZ2 n) (u v:Z n) (a b c:H)
  (g:H0) (e:Z (m+3)->H0):
  (next (Sc (aj m)))^[ba n u v a b]
      (Y (cfg .iJ (aa n u v a b c (aS d) g e))) =
    Y (cfg .ag (aa n u v a b (c+dQ.ft d (u,a) (v,b)) (aS d) g e)) := by
  let z := aa n u v a b c (aS d) g e
  have first := g2 (aj m) (y1 m) .iJ .vv qy
    rfl (fun _ => rfl) z u.val v.val rfl rfl rfl
  by_cases p : u = v
  · subst v
    have A : qy (compare u.val u.val) = .ag := by simp [qy]
    rw [A] at first
    have x : dQ.ft d (u,a) (u,b) = 0 := by simp [dQ.ft]
    have C : ba n u u a b = 2*min u.val u.val+2 := by simp [ba]
    simpa only [x,UV,C] using first
  · have q : u.val ≠ v.val := fun h => p (Ty h)
    let i := decide (u.val<v.val)
    have y : z (nV m).src = af a := by simp [z, aa, b5.aa, nV, ai]
    have B : z (nV m).dst = af b := by simp [z, aa, b5.aa, nV, ai]
    have t := g2 (aj m) (nV m) (.bQ i) (.uq i) (zM i)
      rfl (fun _ => rfl) z a b y B rfl
    simp only [qy,Nat.compare_eq_eq,q,if_false,Tq] at first
    have r := wb (dg u v a b) d u v a b c g e
    have w := seq first t
    have D := seq w r
    let k := if dg u v a b then v else u
    let o := if dg u v a b then u else v
    have s := cW n u v a b c (aS d) g e (d k o)
    have l := seq (f := next (Sc (aj m))) D (j := 1) (by simpa only [SO] using s)
    rw [Hv d u v a b p] at l
    cases sw : dg u v a b <;> simpa [ba,q,z,k,o,sw,SH] using l
lemma d4 {n} (u v : Z n) (a b : H) : ba n u v a b <= 5*n^2+6*n+2*min a b+5 := by
  let c := dg u v a b
  let r : Z n := if c then v else u
  let s : Z n := if c then u else v
  have d := (b5.kU (fun _ _ : Z n => false) r s [] (fun _ : Z 0 => [])).steps_le_m
  change 5*(r.val*n+s.val)+4*r.val+7 <= 5*n^2+4*n at d
  have f : r.val = if c then v.val else u.val := by cases h : c <;> simp [r,h]
  have g : s.val = if c then u.val else v.val := by cases h : c <;> simp [s,h]
  rw [f,g] at d
  have j := u.isLt
  have i := UD u.val v.val
  by_cases e : u.val=v.val
  · simp only [ba, e, if_true, UV, Nat.min_self]
    omega
  · simp only [ba, e, if_false]
    dsimp only [c] at d
    omega
def x9{m n}(e:qZ2 n) (u v:Z n) (a b c:H)
  (f:H0) (d:Z (m+3)->H0):
  Sa (aC m).step (cfg .iJ (aa n u v a b c (aS e) f d))
   (Y (cfg .ag (aa n u v a b (c+dQ.ft e (u,a) (v,b))
    (aS e) f d))) (5*n^2+6*n+2*min a b+5):=
 ⟨⟨_,pJ e u v a b c f d⟩,d4 u v a b⟩
end gH
end
section
namespace eK
open Computability Turing
open a7 (aQ ay af aL an)
open bf (cfg AddPorts)
open bJ (al a0)
open dV (dd fB aq)
open ck (c6 eI dB dW)
open a9 (bR)
open b3 (next)
open dQ (ft j4 gB kF)
open bX (aS)
inductive zh where | source (lab:Bool) | dY (lab:Bool) | tmp deriving DecidableEq,Fintype
abbrev DP:=gH.ah 0
abbrev ah (m:H):=DP⊕(zh⊕Z m)
abbrev src (m:H) (a:Bool):ah m:=.inr (.inl (.source a))
abbrev dY (m:H) (a:Bool):ah m:=.inr (.inl (.dY a))
abbrev tmp (m:H):ah m:=.inr (.inl .tmp)
def g4 (m:H):Bool->ah m
 | false=>.inl (.inl .row)
 | true=>.inl (.inr (gH.ix 0 0))
inductive aN where
 | aA (lab:Bool) | aR (lab:Bool) | a6 (lab:Bool) | f4 (pc:gH.ak)
 | clear (lab:Bool) | ag | jT deriving DecidableEq,Fintype
def bY (m:H) (a:Bool):AddPorts (ah m) where
 src:=src m a
 dst:=dY m a
 tmp:=tmp m
 sd:=by simp
 ts:=by simp
 td:=by simp
def we:Bool->aN | false=>.a6 true | true=>.f4 .iJ
def eR:Bool->aN | false=>.clear true | true=>.a6 false
def uD:gH.ak->aN | .ag=>.clear false | l=>.f4 l
def aj (m:H):aN->ay (ah m) aN
 | .aA lab=>dB (bY m lab) (.aA lab) (.aR lab)
 | .aR lab=>dW (bY m lab) (.aR lab) (if lab then .a6 false else .aA true)
 | .a6 lab=>c6 (dY m lab) (an (if lab then .jT else .ag)) fun z=>
  if z=.comma then an (we lab) else
  if z=aL then .push (g4 m lab) (fun _=>aL) (an (.a6 lab)) else an .jT
 | .f4 pc=>dd uD (gH.aj 0 pc)
 | .clear lab=>bR (g4 m lab) (.clear lab) (eR lab)
 | .ag | .jT=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=src m false
 k₁:=.inl (.inr (gH.ix 0 2))
 Γ _:=aQ
 Λ:=aN
 main:=.aA false
 σ:=Bool
 initialState:=false
 m:=aj m
structure cb (m n:H) where
 adj:qZ2 n
 cM:Z n
 aP:H
 out:H0
 ext:qZ1 (Z m)
def zP{m}(s t w z b:H0) (a:qZ1 (Z m)):zh⊕Z m->H0
 | .inl (.source false)=>s | .inl (.source true)=>t
 | .inl (.dY false)=>w | .inl (.dY true)=>z | .inl .tmp=>b
 | .inr i=>a i
def aa{m n}(d:cb m n) (s t:H0) (u b c:H) (w z a:H0):qZ1 (ah m):=
 aq (gH.aa (m:=0) n u d.cM b d.aP c (aS d.adj) d.out (fun _=>[]))
  (zP s t w z a d.ext)
def gC{m n}(e:Bool) (d:cb m n) (s t:H0) (f c:H)
  (g:H0) (a:H) (b:H0):=
 if e then aa d s t f a c g b [] else aa d s t a f c b g []
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
variable{m n:H}(d:cb m n) (s t:H0) (lab:Bool) (b4 c:H) (ow:H0)
@[simp] private lemma QI (a:H) (inp:H0):
 gC lab d s t b4 c ow a inp (dY m lab)=inp:=by cases lab<;>rfl
@[simp] private lemma IE (a:H) (inp:H0):
 gC lab d s t b4 c ow a inp (g4 m lab)=af a:=by cases lab<;>rfl
lemma Df (a:H) (e x:H0):Sb (gC lab d s t b4 c ow a e)
  (dY m lab) x=gC lab d s t b4 c ow a x:=by
 cases lab<;>funext p<;>rcases p with p|(p|p)<;>first | rfl | cases p with
  | source b=>cases b<;>rfl | dY b=>cases b<;>rfl | tmp=>rfl
lemma Da (a b:H) (e:H0):Sb (gC lab d s t b4 c ow a e)
  (g4 m lab) (af b)=gC lab d s t b4 c ow b e:=by
 cases lab<;>funext p<;>rcases p with (p|i)|p<;>first | rfl | cases p<;>rfl | fin_cases i<;>rfl
private lemma yk (x a:H) (b:H0):
  (next (Sc (aj m)))^[x+1]
   (Y (cfg (.a6 lab) (gC lab d s t b4 c ow a (a0 x++b))))=
  Y (cfg (we lab) (gC lab d s t b4 c ow (a+x) b)):=by
 induction x generalizing a with
 | zero=>
  simp [a0,af,next,cfg,Sc,aj,Sd,c6,an,Df]
 | succ x ih=>
  have h:next (Sc (aj m))
    (Y (cfg (.a6 lab) (gC lab d s t b4 c ow a (a0 (x+1)++b))))=
    Y (cfg (.a6 lab) (gC lab d s t b4 c ow (a+1) (a0 x++b))):=by
   have e:=Da d s t lab b4 c ow a (a+1) (a0 x++b)
   simp only [af,Sg] at e
   simp [a0,af,Sg,next,cfg,Sc,aj,Sd,c6,an,aL,Df,
    a7.af] at e ⊢
   exact e
  rw [Se,h,ih]
  rw [show a+1+x=a+(x+1) by omega]
lemma z8 (a:H) (b:H0):
  (next (Sc (aj m)))^[a+1] (Y (cfg (.clear lab) (gC lab d s t b4 c ow a b)))=
   Y (cfg (eR lab) (gC lab d s t b4 c ow 0 b)):=by
 have h:=a9.da (aj m) (g4 m lab) (.clear lab) (eR lab) rfl
  (gC lab d s t b4 c ow a b)
 rw [IE] at h
 have e:Sb (gC lab d s t b4 c ow a b) (g4 m lab) []=
   gC lab d s t b4 c ow 0 b:=Da d s t lab b4 c ow a 0 b
 simpa only [af,Sn,e,a9.aG,cfg] using h
lemma Eo (u:Z n) (b c:H) (w z:H0):
  (next (Sc (aj m)))^[gH.ba n u d.cM b d.aP]
   (Y (cfg (.f4 .iJ) (aa d s t u b c w z [])))=
   Y (cfg (.clear false) (aa d s t u b (c+ft d.adj (u,b) (d.cM,d.aP)) w z [])):=by
 have a (l:gH.ak) (h:l≠.ag):
   aj m (uD l)=dd uD (gH.aj 0 l):=by
  cases l<;>first | rfl | contradiction
 let h:=dV.j5 uD (zP s t w z [] d.ext) (gH.aj 0)
  (aj m) .ag rfl a _ _ rfl (gH.x9 (m:=0) d.adj u d.cM b d.aP c d.out (fun _=>[]))
 exact h.evals_in_steps
def f2{n}(p:List (Z n×H)):=al (p.map (fun x=>x.1.val))
def ej{n}(p:List (Z n×H)):=al (p.map Prod.snd)
def lT{m n}(d:cb m n) (x:Z n×H):=(x.1.val+1)+(x.2+1)+
 gH.ba n x.1 d.cM x.2 d.aP+(x.1.val+1)+(x.2+1)
def cQ{m n}(d:cb m n) (p:List (Z n×H)):=(p.map (lT d)).sum+1
lemma kH (p:List (Z n×H)) (acc:H):
  (next (Sc (aj m)))^[cQ d p]
   (Y (cfg (.a6 false) (aa d s t 0 0 acc (f2 p) (ej p) [])))=
   Y (cfg .ag (aa d s t 0 0 (acc+gB d.adj p (d.cM,d.aP)) [] [] [])):=by
 induction p generalizing acc with
 | nil=>rfl
 | cons x p ih=>
  rcases x with⟨u,b⟩
  let w:=f2 p
  let z:=ej p
  let a:=ft d.adj (u,b) (d.cM,d.aP)
  have h₁:=yk d s t false 0 acc (a0 b++z) u.val 0 w
  have h₂:=yk d s t true u.val acc w b 0 z
  have h₃:=Eo d s t u b acc w z
  have h₄:=z8 d s t false b (acc+a) z u.val w
  have h₅:=z8 d s t true 0 (acc+a) w b z
  simp only [Si,gC,if_true,SC,if_false,we] at h₁ h₂
  simp only [gC,if_true,SC,if_false,eR] at h₄ h₅
  have c:=seq (seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅) (ih (acc+a))
  simpa only [cQ,SG,Tr,lT,f2,ej,bJ.jk,
   gC,SC,if_false,if_true,w,z,a,gB,j4,SH] using c
lemma GA (c:H):
  (next (Sc (aj m)))^[2*s.length+2] (Y (cfg (.aA false) (aa d s t 0 0 c [] [] [])))=
   Y (cfg (.aA true) (aa d s t 0 0 c s [] [])):=by
 have a (l w cp:H0):(bY m false).aq (aa d s t 0 0 c [] [] []) l w cp=aa d l t 0 0 c w [] cp:=by
  funext p;rcases p with p|(p|p)
  · rfl
  · cases p with | source b=>cases b<;>rfl | dY b=>cases b<;>rfl | tmp=>rfl
  · rfl
 simpa only [a,Sj] using eI (aj m) (bY m false) (.aA false) (.aR false) (.aA true) rfl rfl
  (aa d s t 0 0 c [] [] []) s []
lemma GB (c:H):
  (next (Sc (aj m)))^[2*t.length+2] (Y (cfg (.aA true) (aa d s t 0 0 c s [] [])))=
   Y (cfg (.a6 false) (aa d s t 0 0 c s t [])):=by
 have a (l w cp:H0):(bY m true).aq (aa d s t 0 0 c s [] []) l w cp=aa d s l 0 0 c s w cp:=by
  funext p;rcases p with p|(p|p)
  · rfl
  · cases p with | source b=>cases b<;>rfl | dY b=>cases b<;>rfl | tmp=>rfl
  · rfl
 simpa only [a,Sj] using eI (aj m) (bY m true) (.aA true) (.aR true) (.a6 false) rfl rfl
  (aa d s t 0 0 c s [] []) t []
def ba{m n}(d:cb m n) (p:List (Z n×H)):=
 2*(f2 p).length+2+(2*(ej p).length+2)+cQ d p
lemma MJ (p:List (Z n×H)) (acc:H):
  (next (Sc (aj m)))^[ba d p]
   (Y (cfg (.aA false) (aa d (f2 p) (ej p) 0 0 acc [] [] [])))=
  Y (cfg .ag (aa d (f2 p) (ej p) 0 0
   (acc+gB d.adj p (d.cM,d.aP)) [] [] [])):=
 seq (seq (GA d (f2 p) (ej p) acc) (GB d (f2 p) (ej p) acc))
  (kH d (f2 p) (ej p) p acc)
lemma Mn (c:qZ2 n) (x y:Z n×H):ft c x y=ft c y x:=by
 rcases x with⟨u,a⟩
 rcases y with⟨v,b⟩
 simp only [ft,Vs,TB]
 split_ifs<;>first | rfl | omega
lemma sum_comm (p:List (Z n×H)):gB d.adj p (d.cM,d.aP)=kF d.adj p (d.cM,d.aP):=by
 induction p with
 | nil=>rfl
 | cons x p ih=>
  simp only [gB,kF,j4] at ih ⊢
  rw [Mn d.adj x (d.cM,d.aP),ih]
def bF{m n}(d:cb m n) (p:List (Z n×H)):=
 4*((f2 p).length+(ej p).length)+p.length*(5*n^2+6*n+2*d.aP+5)+5
lemma d4 (p:List (Z n×H)):ba d p<=bF d p:=by
 induction p with
 | nil=>simp [ba,bF,f2,ej,cQ]
 | cons x p ih=>
  have h:=gH.d4 x.1 d.cM x.2 d.aP
  have a:=Nat.min_le_right x.2 d.aP
  simp only [ba,bF,cQ,f2,ej,lT,SG,Tr,
   bJ.jk,Su,bJ.k5,
   Sl,Us,one_mul] at ih ⊢
  omega
def r6 (p:List (Z n×H)) (acc:H):
  Sa (aC m).step (cfg (.aA false) (aa d (f2 p) (ej p) 0 0 acc [] [] []))
   (Y (cfg .ag (aa d (f2 p) (ej p) 0 0 (acc+gB d.adj p (d.cM,d.aP)) [] [] []))) (bF d p):=
 ⟨⟨_,MJ d p acc⟩,d4 d p⟩
end eK
end
section
namespace eg
open Computability Turing
open a7 (aQ ay af)
open bf (cfg c1 cJ ig n1)
open cy (bB)
open a9 (bR da)
open eK (f2 ej)
open b3 (next)
open dQ (gB kF bq)
abbrev ah:=eK.ah 10
abbrev ext (i:Z 10):ah:=.inr (.inr i)
abbrev Cv:ah:=.inl (.inr (gH.ix 0 2))
abbrev PY:ah:=.inl (.inr (gH.ix 0 1))
abbrev yB:ah:=ext 6
abbrev vR:=eK.aN
inductive e4 where | first | di | fO deriving DecidableEq
instance:Fintype e4 where
 elems:={.first,.di,.fO}
 complete x:=by cases x<;>simp
inductive aN where
 | bG (fO:Bool) (pc:vR)
 | mul (p:e4) | add (p:e4) | aR (p:e4) | aJ (p:e4) | clear (p:e4)
 | ag
 deriving DecidableEq,Fintype
def Dr:ah->ah
 | .inl (.inr i)=>if i.val=2 then ext 2 else .inl (.inr i)
 | .inr (.inl (.source false))=>ext 0
 | .inr (.inl (.source true))=>ext 1
 | .inr (.inr i)=>match i.val with
  | 0=>eK.src 10 false
  | 1=>eK.src 10 true
  | 2=>Cv
  | _=>ext i
 | p=>p
def Pp:ah ≃ ah:=⟨Dr,Dr,by decide,by decide⟩
def aM (a:Bool):ah ≃ ah:=if a then Pp else Sq _
def n5 (a:Bool):vR->aN
 | .ag=>if a then .mul .first else .bG true (.aA false)
 | l=>.bG a l
def src:e4->ah | .first=>Cv | .di=>ext 5 | .fO=>ext 2
def dst:e4->ah | .first=>ext 5 | .di | .fO=>yB
def ee:e4->ah | .first | .di=>ext 3 | .fO=>ext 4
def lE:e4->aN | .first=>.mul .di | .di=>.mul .fO | .fO=>.clear .first
def eR:e4->aN | .first=>.clear .di | .di=>.clear .fO | .fO=>.ag
def ek (p:e4):c1 ah where
 src:=src p
 dst:=dst p
 tmp:=ext 7
 ee:=ee p
 aU:=ext 8
 sd:=by cases p<;>decide
 ts:=by cases p<;>decide
 td:=by cases p<;>decide
 l8:=by cases p<;>decide
 js:=by cases p<;>decide
 jm:=by cases p<;>decide
def aj:aN->ay ah aN
 | .bG sm pc=>bW.bd (aM sm) (n5 sm) (eK.aj 10 pc)
 | .mul p=>ig (ek p) (.add p) (.aJ p)
 | .add p=>cJ (ek p).toAddPorts (.add p) (.aR p)
 | .aR p=>bB (ext 7) (src p) (.aR p) (.mul p)
 | .aJ p=>bB (ext 8) (ee p) (.aJ p) (lE p)
 | .clear p=>bR (src p) (.clear p) (eR p)
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=.inl (.inl .bm)
 k₁:=yB
 Γ _:=aQ
 Λ:=aN
 main:=.bG false (.aA false)
 σ:=Bool
 initialState:=false
 m:=aj
structure cb (n:H) where
 adj:qZ2 n
 cM:Z n
 aP:H
 p:List (Z n×H)
 s:List (Z n×H)
 t:H
 db:H
 out:H0
 aU:H0
def dT{n}(d:cb n) (a:Bool):=if a then d.s else d.p
def lY{n}(d:cb n) (a:Bool) (e b c:H):eK.cb 10 n where
 adj:=d.adj
 cM:=d.cM
 aP:=d.aP
 out:=d.out
 ext i:=match i.val with
  | 0=>f2 (dT d (!a)) | 1=>ej (dT d (!a))
  | 2=>af e | 3=>af d.t | 4=>af d.db | 5=>af b
  | 6=>af c | 7 | 8=>[] | _=>d.aU
def uF{n}(d:cb n) (a:Bool) (b f c e:H):=
 eK.aa (lY d a f c e) (f2 (dT d a)) (ej (dT d a)) 0 0 b [] [] []
def aa{n}(d:cb n) (a c b e:H):=uF d false a c b e
lemma MD{n}(d:cb n) (c:Bool) (a e f g:H):
  uF d c a e f g∘(aM c).symm=
   aa d (if c then e else a) (if c then a else e) f g:=by
  cases c
  · rfl
  · funext k
    rcases k with (s | i) | (r | j)
    · cases s <;> rfl
    · fin_cases i <;> rfl
    · cases r with | source b => cases b <;> rfl | dY b => cases b <;> rfl | tmp => rfl
    · fin_cases j <;> rfl
def vb{n}(d:cb n) (p:List (Z n×H)):=eK.ba (lY d false 0 0 0) p
private lemma aF{n}(d:cb n) (a:Bool) (b c e f:H):
  let i:=gB d.adj (dT d a) (d.cM,d.aP)
  (next (Sc aj))^[vb d (dT d a)] (Y (cfg (.bG a (.aA false))
   (aa d (if a then c else b) (if a then b else c) e f)))=
   Y (cfg (n5 a .ag) (aa d (if a then c else b+i) (if a then b+i else c) e f)):=by
 dsimp only
 have k (l:vR) (h:l≠.ag):aj (n5 a l)=
   bW.bd (aM a) (n5 a) (eK.aj 10 l):=by
  cases l<;>first | rfl | contradiction
 let d':=lY d a c e f
 let j:=dT d a
 let h:=bW.eY (aM a) (n5 a) (eK.aj 10) aj
  .ag rfl k _ _ rfl (eK.r6 d' j b)
 have g:=h.evals_in_steps
 change (next (Sc aj))^[vb d j] (Y (cfg (.bG a (.aA false))
  (uF d a b c e f∘(aM a).symm)))=
  Y (cfg (n5 a .ag) (uF d a (b+gB d.adj j (d.cM,d.aP)) c e f∘(aM a).symm)) at g
 simpa only [MD] using g
def val:e4->H->H->H->H
 | .first,pre,_,_=>pre | .di,_,_,cL=>cL | .fO,_,el,_=>el
def w3:e4->H->H->H
 | .first,cL,_=>cL | .di,_,aT | .fO,_,aT=>aT
def pj{n}(d:cb n):e4->H | .first | .di=>d.t | .fO=>d.db
def n0 (a x:H):=a*(2*x+4)+2
def ye{n}(d:cb n) (p:e4) (a c b e:H):=
 let z:=w3 p b e+pj d p*val p a c b
 match p with
 | .first=>aa d a c z e
 | .di | .fO=>aa d a c b z
private lemma dG{n}(d:cb n) (p:e4) (c g e h:H):
  (next (Sc aj))^[n0 (pj d p) (val p c g e)]
   (Y (cfg (.mul p) (aa d c g e h)))=
  Y (cfg (lE p) (ye d p c g e h)):=by
 let x:=val p c g e
 let a:=w3 p e h
 let f:=pj d p
 have l:(ek p).aq (aa d c g e h) (af x) (af a) [] (af f) []=
   aa d c g e h:=by
  cases p<;>funext k<;>rcases k with (s | i) | (r | j)
  all_goals first
   | cases s<;>rfl
   | fin_cases i<;>rfl
   | fin_cases j<;>rfl
   | cases r with
    | source b=>cases b<;>rfl
    | dY b=>cases b<;>rfl
    | tmp=>rfl
 have cq:(ek p).aq (aa d c g e h) (af x) (af (a+f*x)) [] (af f) []=
   ye d p c g e h:=by
  cases p<;>funext k<;>rcases k with (s | i) | (r | j)
  all_goals first
   | cases s<;>rfl
   | fin_cases i<;>rfl
   | fin_cases j<;>rfl
   | cases r with
    | source b=>cases b<;>rfl
    | dY b=>cases b<;>rfl
    | tmp=>rfl
 simpa only [l,cq,n0,x,f] using n1 aj (ek p) (.mul p) (.add p) (.aR p)
  (.aJ p) (lE p) rfl rfl rfl rfl (aa d c g e h) x f a
def wL{n}(d:cb n) (p:e4) (a e c b:H):=
 match p with
 | .first=>aa d 0 e c b | .di=>aa d a e 0 b | .fO=>aa d a 0 c b
lemma clear{n}(d:cb n) (p:e4) (a e c g:H):
  (next (Sc aj))^[val p a e c+1] (Y (cfg (.clear p) (aa d a e c g)))=
   Y (cfg (eR p) (wL d p a e c g)):=by
 have l:aa d a e c g (src p)=af (val p a e c):=by cases p<;>rfl
 have f:Sb (aa d a e c g) (src p) []=wL d p a e c g:=by
  cases p<;>funext k<;>rcases k with (s | i) | (r | j)
  all_goals first
   | cases s<;>rfl
   | fin_cases i<;>rfl
   | fin_cases j<;>rfl
   | cases r with
    | source b=>cases b<;>rfl
    | dY b=>cases b<;>rfl
    | tmp=>rfl
 have h:=da aj (src p) (.clear p) (eR p) rfl (aa d a e c g)
 rw [l,f] at h
 simpa only [af,Sn,a9.aG,cfg] using h
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
def oS (t f a b:H):=n0 t a+n0 t (t*a)+n0 f b+(a+1)+(t*a+1)+(b+1)
def ba{n}(d:cb n):=
 vb d d.p+vb d d.s+oS d.t d.db
  (gB d.adj d.p (d.cM,d.aP)) (kF d.adj d.s (d.cM,d.aP))
def aZ{n}(d:cb n):=bq d.adj d.t d.p d.db d.s d.cM d.aP
lemma Os{n}(d:cb n) (acc:H):
  (next (Sc aj))^[ba d] (Y (cfg (.bG false (.aA false)) (aa d 0 0 0 acc)))=
   Y (cfg .ag (aa d 0 0 0 (acc+aZ d))):=by
 let a:=gB d.adj d.p (d.cM,d.aP)
 let b:=kF d.adj d.s (d.cM,d.aP)
 have h₁:=aF d false 0 0 0 acc
 have h₂:=aF d true 0 a 0 acc
 have e:gB d.adj d.s (d.cM,d.aP)=b:=eK.sum_comm (lY d false 0 0 0) d.s
 simp only [dT,SC,if_false,if_true,Si,n5] at h₁ h₂
 rw [e] at h₂
 have h₃:=dG d .first a b 0 acc
 have h₄:=dG d .di a b (d.t*a) acc
 have h₅:=dG d .fO a b (d.t*a) (acc+d.t*(d.t*a))
 have h₆:=clear d .first a b (d.t*a) (acc+d.t*(d.t*a)+d.db*b)
 have h₇:=clear d .di 0 b (d.t*a) (acc+d.t*(d.t*a)+d.db*b)
 have h₈:=clear d .fO 0 b 0 (acc+d.t*(d.t*a)+d.db*b)
 simp only [ye,w3,val,pj,lE,Si] at h₃ h₄ h₅
 simp only [wL,val,eR] at h₆ h₇ h₈
 have h:=seq (seq (seq (seq (seq (seq (seq h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
 have c:acc+d.t*(d.t*a)+d.db*b=acc+aZ d:=by
  simp only [aZ,bq,a,b];ring
 rw [c] at h
 simpa only [ba,oS,a,b,SH] using h
def u9{n}(d:cb n) (a:List (Z n×H)):=eK.bF (lY d false 0 0 0) a
def bF{n}(d:cb n):=u9 d d.p+u9 d d.s+oS d.t d.db d.p.length d.s.length
lemma d4{n}(d:cb n):ba d<=bF d:=by
 have a:=eK.d4 (lY d false 0 0 0) d.p
 have b:=eK.d4 (lY d false 0 0 0) d.s
 apply SJ (SJ a b)
 have e:gB d.adj d.p (d.cM,d.aP)<=d.p.length:=
  dQ.va _ (fun _=>dQ.tg _ _ _) _
 have c:kF d.adj d.s (d.cM,d.aP)<=d.s.length:=
  dQ.va _ (fun _=>dQ.tg _ _ _) _
 unfold oS n0
 gcongr
def Ot{n}(d:cb n) (acc:H):Sa aC.step
  (cfg (.bG false (.aA false)) (aa d 0 0 0 acc)) (Y (cfg .ag (aa d 0 0 0 (acc+aZ d)))) (bF d):=
 ⟨⟨_,Os d acc⟩,d4 d⟩
end eg
end
section
namespace dE
open Computability Turing
open a7 (aQ ay af aL an)
open bf (AddPorts cfg)
open dV (aq dd)
open ck (eI dB dW)
open d3 (eT eW g2)
open a9 (bR da)
open cy (bB)
open b3 (next bI)
abbrev cb:=eg.cb
abbrev vW:=eg.aN
inductive Aux where | aD | aX | cP | gr | tmp deriving DecidableEq
instance:Fintype Aux where
 elems:={.aD,.aX,.cP,.gr,.tmp}
 complete x:=by cases x<;>simp
inductive Reg where | aD | mc | aX | bq | cP | gr | tmp deriving DecidableEq
inductive qg where | mU | rQ | ob | po deriving DecidableEq
instance:Fintype qg where
 elems:={.mU,.rQ,.ob,.po}
 complete x:=by cases x<;>simp
inductive aN where
 | aA (aV:Bool) | aR (aV:Bool) | aK (first:Bool) | bq (first:Bool) (pc:vW)
 | compare | tH (o:Ordering) | clear (a:qg) | cd | gs | ag
 deriving DecidableEq,Fintype
abbrev ah:=eg.ah⊕Aux
def bO:Reg->ah
 | .aD=>.inr .aD | .mc=>.inl eg.PY
 | .aX=>.inr .aX | .bq=>.inl eg.yB
 | .cP=>.inr .cP | .gr=>.inr .gr | .tmp=>.inr .tmp
def g3 (a:Bool):Reg:=if a then .mc else .aD
def k2 (a:Bool):Reg:=if a then .cP else .aX
def hM (a:Bool):aN:=if a then .cd else .aK true
def bY (a:Bool):AddPorts ah:=⟨bO (g3 a),bO (k2 a),bO .tmp,
 by cases a<;>decide,by cases a<;>decide,by cases a<;>decide⟩
def hV:AddPorts ah:=⟨bO .bq,bO .gr,bO .tmp,by decide,by decide,by decide⟩
def kW:qg->Reg
 | .mU=>.cP | .rQ=>.gr | .ob=>.bq | .po=>.mc
def eR:qg->aN
 | .mU=>.clear .rQ | .rQ=>.aA true | .ob=>.gs | .po=>.ag
def jC (o:Ordering):aN:=if o=.lt then .clear .mU else .clear .ob
def wh (first:Bool):aN:=if first then .clear .mU else .compare
def j3 (first:Bool):vW->aN
 | .ag=>wh first | l=>.bq first l
def aj:aN->ay ah aN
 | .aA aV=>dB (bY aV) (.aA aV) (.aR aV)
 | .aR aV=>dW (bY aV) (.aR aV) (hM aV)
 | .aK first=>.pop (bO .aX) (fun _ s=>s.isSome) (.branch id (an (.bq first (.bG false (.aA false)))) (an (.clear .po)))
 | .bq first pc=>dd (j3 first) (eg.aj pc)
 | .compare=>eT hV .compare .tH
 | .tH o=>eW hV (.tH o) (jC o)
 | .clear s=>bR (bO (kW s)) (.clear s) (eR s)
 | .cd=>bB (bO .bq) (bO .gr) .cd .gs
 | .gs=>.push (bO .mc) (fun _=>aL) (an (.aK false))
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=.inr .aD
 k₁:=.inr .cP
 Γ _:=aQ
 Λ:=aN
 main:=.aA false
 σ:=Bool
 initialState:=false
 m:=aj
def jt (k i f c a b t:H):Reg->H
 | .aD=>k | .mc=>i | .aX=>f | .bq=>c | .cP=>a | .gr=>b | .tmp=>t
def f5{n}(d:cb n) (r:Reg->H):qZ1 ah:=
 aq (eg.aa {d with aP:=r .mc} 0 0 0 (r .bq))
  (fun s=>af (r (match s with | .aD=>.aD | .aX=>.aX | .cP=>.cP | .gr=>.gr | .tmp=>.tmp)))
def aa{n}(d:cb n) (k i f c a b:H):=f5 d (jt k i f c a b 0)
@[simp] private lemma get{n}(d:cb n) (r:Reg->H) (s:Reg):f5 d r (bO s)=af (r s):=by cases s<;>rfl
lemma set{n}(d:cb n) (r:Reg->H) (s:Reg) (v:H):
 Sb (f5 d r) (bO s) (af v)=f5 d (Sb r s v):=by cases s<;>(funext ix;fin_cases ix<;>rfl)
@[simp] private lemma oi (k i f c a b t v:H) (s:Reg):
  Sb (jt k i f c a b t) s v=
   jt (if s=.aD then v else k) (if s=.mc then v else i) (if s=.aX then v else f)
    (if s=.bq then v else c) (if s=.cP then v else a) (if s=.gr then v else b) (if s=.tmp then v else t):=by
 cases s<;>funext r<;>cases r<;>rfl
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}(h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
variable{n:H}(d:cb n)
def aZ (i:H):=eg.aZ {d with aP:=i}
def uY (i:H):=eg.ba {d with aP:=i}
lemma yC (first:Bool) (k i f a b:H):
  (next (Sc aj))^[uY d i] (Y (cfg (.bq first (.bG false (.aA false))) (aa d k i f 0 a b)))=
   Y (cfg (wh first) (aa d k i f (aZ d i) a b)):=by
 have m (l:vW) (h:l≠.ag):aj (j3 first l)=dd (j3 first) (eg.aj l):=by
  cases l<;>first | rfl | contradiction
 let r:=jt k i f 0 a b 0
 let e:=fun s:Aux=>af (r (match s with | .aD=>.aD | .aX=>.aX | .cP=>.cP | .gr=>.gr | .tmp=>.tmp))
 let h:=dV.j5 (j3 first) e eg.aj aj
  .ag rfl m _ _ rfl (eg.Ot {d with aP:=i} 0)
 have g:=h.evals_in_steps
 have n (c:H):aq (eg.aa {d with aP:=i} 0 0 0 c) e=
   aa d k i f c a b:=by
  funext ix
  rcases ix with j | s
  · rfl
  · cases s<;>rfl
 change (next (Sc aj))^[uY d i]
  (Y (cfg (.bq first (.bG false (.aA false))) (aq (eg.aa {d with aP:=i} 0 0 0 0) e)))=
   Y (cfg (wh first) (aq (eg.aa {d with aP:=i} 0 0 0 (0+aZ d i)) e)) at g
 simpa only [n,Si] using g
private lemma mB (s:qg) (r:Reg->H):
  (next (Sc aj))^[r (kW s)+1] (Y (cfg (.clear s) (f5 d r)))=
  Y (cfg (eR s) (f5 d (Sb r (kW s) 0))):=by
 have h:=da aj (bO (kW s)) (.clear s) (eR s) rfl (f5 d r)
 have a:Sb (f5 d r) (bO (kW s)) []=f5 d (Sb r (kW s) 0):=set d r (kW s) 0
 simpa only [get,a,af,Sn,cfg,a9.aG] using h
lemma tK (a:Bool) (r:Reg->H) (g:r (k2 a)=0) (c:r .tmp=0):
  (next (Sc aj))^[2*r (g3 a)+2] (Y (cfg (.aA a) (f5 d r)))=
  Y (cfg (hM a) (f5 d (Sb r (k2 a) (r (g3 a))))):=by
 have e:(bY a).aq (f5 d r) (af (r (g3 a))) [] []=f5 d r:=by
  have b:(bY a).aq (f5 d r) (af (r (g3 a))) (af (r (k2 a)))
    (af (r .tmp))=f5 d r:=by cases a<;>(funext ix;fin_cases ix<;>rfl)
  simpa only [g,c,af,Uu] using b
 have f:(bY a).aq (f5 d r) (af (r (g3 a))) (af (r (g3 a))) []=
   f5 d (Sb r (k2 a) (r (g3 a))):=by
  have b:(bY a).aq (f5 d r) (af (r (g3 a))) (af (r (g3 a)))
    (af (r .tmp))=f5 d (Sb r (k2 a) (r (g3 a))):=by
   cases a<;>(funext ix;fin_cases ix<;>rfl)
  simpa only [c,af,Uu] using b
 have h:=eI aj (bY a) (.aA a) (.aR a) (hM a) rfl rfl
  (f5 d r) (af (r (g3 a))) []
 rw [Sj,e,f] at h
 simpa only [af,Sn] using h
lemma LG (k i f c a:H):
  (next (Sc aj))^[c+1] (Y (cfg .cd (aa d k i f c a 0)))=
  Y (cfg .gs (aa d k i f 0 a c)):=by
 have b:bI (aa d k i f c a 0) (bO .bq) (bO .gr) (af c) (af 0)=aa d k i f c a 0:=by (funext ix;fin_cases ix<;>rfl)
 have e:bI (aa d k i f c a 0) (bO .bq) (bO .gr) [] (af c)=aa d k i f 0 a c:=by (funext ix;fin_cases ix<;>rfl)
 have h:=cy.ks aj (aa d k i f c a 0) (source:=bO .bq) (a8:=bO .gr)
  (cd:=aN.cd) (bT:=aN.gs) (by decide) rfl c 0
 simpa only [cy.aG,cfg,Si,b,e] using h
lemma Dp (k i f a b:H):
  next (Sc aj) (Y (cfg .gs (aa d k i f 0 a b)))=
   Y (cfg (.aK false) (aa d k (i+1) f 0 a b)):=by
 change Y (cfg (aN.aK false) (Sb (aa d k i f 0 a b) (bO .mc)
  (aL::aa d k i f 0 a b (bO .mc))))=_
 simp only [aa,get,jt]
 rw [show aL::af i=af (i+1) by simp [af,Sg],set]
 simp only [oi,reduceCtorEq,if_false,if_true]
def qu (i c a b:H):=(a+1)+(b+1)+(2*i+2)+(c+1)+1
lemma zC (k i f c a b:H):
  (next (Sc aj))^[qu i c a b] (Y (cfg (.clear .mU) (aa d k i f c a b)))=
   Y (cfg (.aK false) (aa d k (i+1) f 0 i c)):=by
 have h₁:=mB d .mU (jt k i f c a b 0)
 have h₂:=mB d .rQ (jt k i f c 0 b 0)
 have h₃:=tK d true (jt k i f c 0 0 0) rfl rfl
 simp only [kW,eR,oi,reduceCtorEq,if_false,if_true] at h₁ h₂
 simp only [k2,g3,hM,if_true,oi,reduceCtorEq,if_false] at h₃
 exact seq (seq (seq (seq h₁ h₂) h₃) (LG d k i f c i)) (j:=1) (by simpa only [SO] using Dp d k i f i c)
lemma Ny (k i f c a b:H):
  (next (Sc aj))^[c+1+1] (Y (cfg (.clear .ob) (aa d k i f c a b)))=
   Y (cfg (.aK false) (aa d k (i+1) f 0 a b)):=by
 have e:=mB d .ob (jt k i f c a b 0)
 simp only [kW,eR,oi,reduceCtorEq,if_false,if_true] at e
 exact seq e (j:=1) (by simpa only [SO,aa] using Dp d k i f a b)
def gJ (a:Option H):=a.getD 0
def jD (a:Option H):=(a.map (aZ d)).getD 0
def choose (b:Option H) (i:H):=
 match b with | none=>some i | some a=>if aZ d i<aZ d a then some i else some a
def nw (i:H) (b:Option H):=
 uY d i+match b with
  | none=>qu i (aZ d i) 0 0
  | some a=>(2*min (aZ d i) (aZ d a)+2)+
   if aZ d i<aZ d a then qu i (aZ d i) a (aZ d a) else aZ d i+1+1
lemma ED (k i f:H) (e:Option H):
  (next (Sc aj))^[nw d i e] (Y (cfg (.bq e.isNone (.bG false (.aA false)))
   (aa d k i f 0 (gJ e) (jD d e))))=
  Y (cfg (.aK false) (aa d k (i+1) f 0 (gJ (choose d e i)) (jD d (choose d e i)))):=by
 cases e with
  | none => exact seq (yC d true k i f 0 0) (zC d k i f (aZ d i) 0 0)
  | some a =>
    let c := aZ d i
    let b := aZ d a
    let r := aa d k i f c a b
    have g := g2 aj hV .compare .tH jC rfl (fun _ => rfl) r c b rfl rfl rfl
    by_cases h : c<b
    · have l : jC (compare c b) = .clear .mU := by simp [jC,Tq,h]
      rw [l] at g
      have j := seq (yC d false k i f a b) (seq g (zC d k i f c a b))
      simpa only [nw,choose,Option.isNone_some,gJ,jD,Ti,Tx,
        if_pos (show aZ d i < aZ d a from h),c,b] using j
    · have l : jC (compare c b) = .clear .ob := by simp [jC,Tq,h]
      rw [l] at g
      have j := seq (yC d false k i f a b) (seq g (Ny d k i f c a b))
      simpa only [nw,choose,Option.isNone_some,gJ,jD,Ti,Tx,
        if_neg (show ¬aZ d i < aZ d a from h),c,b] using j
private lemma dA (first:Bool) (k i f a b:H):
  next (Sc aj) (Y (cfg (.aK first) (aa d k i (f+1) 0 a b)))=
  Y (cfg (.bq first (.bG false (.aA false))) (aa d k i f 0 a b)):=by
 let r:=jt k i (f+1) 0 a b 0
 have e:aa d k i (f+1) 0 a b (bO .aX)=aL::af f:=by simp [aa,get,jt,af,Sg]
 have c:Sb (aa d k i (f+1) 0 a b) (bO .aX) (af f)=aa d k i f 0 a b:=by
  simpa only [r,aa,oi,reduceCtorEq,if_false,if_true] using set d r .aX f
 simp only [next,Tn,cfg,Sc,aj,Sd,e,List.head?_cons,Option.isSome_some,
  id_eq,cond_true,List.tail_cons,an,c]
lemma gE (first:Bool) (k i a b:H):
  (next (Sc aj))^[1+(i+1)] (Y (cfg (.aK first) (aa d k i 0 0 a b)))=
  Y (cfg .ag (aa d k 0 0 0 a b)):=by
 have h:next (Sc aj) (Y (cfg (.aK first) (aa d k i 0 0 a b)))=
   Y (cfg (.clear .po) (aa d k i 0 0 a b)):=by
  have e:aa d k i 0 0 a b (bO .aX)=[]:=rfl
  have g:Sb (aa d k i 0 0 a b) (bO .aX) []=aa d k i 0 0 a b:=
   SP _ _
  simp [next,cfg,Sc,aj,Sd,e,an,g]
 have c:=mB d .po (jt k i 0 0 a b 0)
 simp only [kW,eR,oi,reduceCtorEq,if_false,if_true] at c
 exact seq (f:=next (Sc aj)) (i:=1) (by simpa only [SO,aa] using h) c
def b7 (b i:H) (a:Option H):=(Vb i b).foldl (choose d) a
def jb:H->H->Option H->H
 | 0,i,_=>1+(i+1)
 | r+1,i,inc=>1+nw d i inc+jb r (i+1) (choose d inc i)
@[simp] private lemma FM (i:H) (inc:Option H):(choose d inc i).isNone=false:=by
 cases inc with
 | none=>rfl
 | some a=>by_cases h:aZ d i<aZ d a<;>simp [choose,h]
lemma rL (k r i:H) (a:Option H):
  (next (Sc aj))^[jb d r i a] (Y (cfg (.aK a.isNone)
   (aa d k i r 0 (gJ a) (jD d a))))=
   Y (cfg .ag (aa d k 0 0 0 (gJ (b7 d r i a)) (jD d (b7 d r i a)))):=by
 induction r generalizing i a with
 | zero=>exact gE d a.isNone k i (gJ a) (jD d a)
 | succ r ih=>
  have b:=ih (i+1) (choose d a i)
  rw [FM] at b
  exact seq (seq (i:=1) (dA d a.isNone k i r (gJ a) (jD d a))
   (ED d k i r a)) b
lemma Em (b:qZ5) (i:H):
  choose d (b.argmin (aZ d)) i=(b++[i]).argmin (aZ d):=by
 rw [Uc]
 cases h:b.argmin (aZ d) with
 | none=>rfl
 | some a=>rfl
lemma In (b a:qZ5):
  b.foldl (choose d) (a.argmin (aZ d))=(a++b).argmin (aZ d):=by
 induction b generalizing a with
 | nil=>simp
 | cons x b ih=>
  rw [List.foldl_cons,Em,ih]
  simp
def cP (k:H):=(Sx k).argmin (aZ d)
def ba (k:H):=2*k+2+jb d k 0 none
lemma xq (k:H):
  (next (Sc aj))^[ba d k] (Y (cfg (.aA false) (aa d k 0 0 0 0 0)))=
   Y (cfg .ag (aa d k 0 0 0 (gJ (cP d k)) (jD d (cP d k)))):=by
 have a:=tK d false (jt k 0 0 0 0 0 0) rfl rfl
 simp only [k2,g3,hM,SC,if_false,oi,reduceCtorEq,if_true] at a
 have b:=rL d k k 0 none
 have c:b7 d k 0 none=cP d k:=by
  simpa [b7,cP,List.range_eq_range'] using In d (Vb 0 k) []
 rw [c] at b
 exact seq a b
def kr:=d.t^2*d.p.length+d.db*d.s.length
def r2 (k:H):=eg.bF {d with aP:=k}+4*kr d+3*k+10
def bF (k:H):=2*k+2+k*(r2 d k+1)+(k+2)
private lemma vo (i:H):aZ d i<=kr d:=
 dQ.C5 d.adj d.t d.p d.db d.s d.cM i
lemma Oq{i k:H}(a:i<=k):
  uY d i<=eg.bF {d with aP:=k}:=by
 apply (eg.d4 {d with aP:=i}).trans
 simp only [eg.bF,eg.u9,eK.bF,
  eg.lY]
 gcongr
lemma EG (k i:H) (b:Option H) (c:i<=k) (e:gJ b<=k):
  nw d i b<=r2 d k:=by
 have h:=Oq d c
 have g:=vo d i
 unfold r2
 cases b with
 | none=>simp only [nw,qu];omega
 | some a=>
  have f:=vo d a
  change a<=k at e
  have j:=UD (aZ d i) (aZ d a)
  simp only [nw,qu]
  split<;>omega
lemma Lj (k r i:H) (b:Option H) (f:i+r<=k) (c:gJ b<=k):
  jb d r i b<=r*(r2 d k+1)+(k+2):=by
 induction r generalizing i b with
 | zero=>simp only [jb,UI,Si];omega
 | succ r ih=>
  have e:gJ (choose d b i)<=k:=by
   cases b with
   | none=>change i<=k;omega
   | some a=>
    change a<=k at c
    by_cases h:aZ d i<aZ d a<;>simp [choose,gJ,h]<;>omega
  have h₁:=EG d k i b (by omega) c
  have h₂:=ih (i+1) (choose d b i) (by omega) e
  simp only [jb,SF]
  omega
lemma d4 (k:H):ba d k<=bF d k:=by
 have h:=Lj d k k 0 none (by omega) (TX _)
 unfold ba bF
 omega
def IT (k:H):Sa aC.step
  (cfg (.aA false) (aa d k 0 0 0 0 0))
  (Y (cfg .ag (aa d k 0 0 0 (gJ (cP d k)) (jD d (cP d k))))) (bF d k):=
 ⟨⟨_,xq d k⟩,d4 d k⟩
def iC{k}(a:qZ4 n k):=a.map (fun x=>(x.1,x.2.val))
def sQ{k}(b:qZ2 n) (v:Z n) (p s:qZ4 n k)
 (t f:H) (a c:H0):cb n:=⟨b,v,0,iC p,iC s,t,f,a,c⟩
lemma Lq{α c:Type*}(f:α->c) (g:c->H) (h:α->H)
  (d:∀ a,g (f a)=h a) (b:List α):(b.map f).argmin g=(b.argmin h).map f:=by
 induction b using UF with
 | nil=>rfl
 | append_singleton b x ih=>
  simp only [TO,UU,Uc,ih]
  cases ho:b.argmin h with
  | none=>rfl
  | some y=>simp only [Ti,d];split<;>rfl
lemma Ll{k}(b:qZ2 n) (v:Z n)
  (p s:qZ4 n k) (t f:H) (c e:H0) (a:Z k):
    aZ (sQ b v p s t f c e) a=dQ.bq b t p f s v a := by
  have d (x y : Z n × Z k) :
   dQ.ft b (x.1,x.2.val) (y.1,y.2.val)=
    dQ.ft b x y:=by
    simp only [dQ.ft,TB,Vs]
  change t^2*dQ.gB b (iC p) (v,a.val)+
      f*dQ.kF b (iC s) (v,a.val)=_
  unfold dQ.bq
  congr 2
  · unfold dQ.gB iC
    induction p with
    | nil => rfl
    | cons x xs ih => simp only [SG,dQ.j4,d x (v,a),ih]
  · unfold dQ.kF iC
    induction s with
    | nil => rfl
    | cons x xs ih => simp only [SG,dQ.j4,d (v,a) x,ih]
lemma L1{k}[NeZero k] (a:qZ2 n) (v:Z n) (p s:qZ4 n k)
  (t f:H) (b c:H0):
  gJ (cP (sQ a v p s t f b c) k)=
   (dQ.ia a t p f s v:H):=by
 have d:(Sr k).map Uz=Sx k:=by
  apply Tm (by simp);simp
 unfold gJ cP dQ.ia
 rw [<-d,Lq Uz _ _ (Ll a v p s t f b c)]
 cases (Sr k).argmin (dQ.bq a t p f s v)<;>rfl
end dE
end
section
namespace d0
open Computability Turing
open a7 (aQ ay aL af an)
open bf (cfg AddPorts)
open dV (aq dd)
open ck (dB dW eI)
open bJ (al a0)
open b3 (next bI)
open dQ (ia)
open kM (tag)
inductive Aux where | cR | rev | ids | bQ deriving DecidableEq
instance:Fintype Aux where
 elems:={.cR,.rev,.ids,.bQ}
 complete x:=by cases x<;>decide
abbrev ah:=dE.ah⊕Aux
abbrev vN:=dE.aN
abbrev cM:ah:=.inl (.inl (.inl (.inl .cz)))
abbrev cP:ah:=.inl (.inr .cP)
abbrev bq:ah:=.inl (.inr .gr)
abbrev Me:ah:=.inl (.inl (.inr (.inl (.source false))))
abbrev Mf:ah:=.inl (.inl (.inr (.inl (.source true))))
inductive fP where | ids | lZ | l0 deriving DecidableEq
instance:Fintype fP where
 elems:={.ids,.lZ,.l0}
 complete x:=by cases x<;>decide
inductive aN where
 | reverse | aK | a6 | k6 (pc:vN) | comma | aP | g1 | qN
 | aA (c:fP) | aR (c:fP) | ag | jT deriving DecidableEq,Fintype
def g3:fP->ah | .ids=>.inr .cR | .lZ=>Me | .l0=>Mf
def k2:fP->ah | .ids | .lZ=>.inr .ids | .l0=>.inr .bQ
def hM:fP->aN | .ids=>.aA .lZ | .lZ=>.aA .l0 | .l0=>.ag
def bY (c:fP):AddPorts ah where
 src:=g3 c
 dst:=k2 c
 tmp:=.inr .rev
 sd:=by cases c<;>decide
 ts:=by cases c<;>decide
 td:=by cases c<;>decide
def ab:vN->aN | .ag=>.comma | l=>.k6 l
def aj:aN->ay ah aN
 | .reverse=>et.bB (.inr .cR) (.inr .rev) .reverse .aK
 | .aK=>.peek (.inr .rev) (fun _ x=>x.isSome) (.branch id
  (.pop (.inr .rev) (fun _ x=>decide (x=Y .comma)) (.branch id
   (.push (.inr .cR) (fun _=>.comma) (an .a6)) (an .jT))) (an (.aA .ids)))
 | .a6=>.peek (.inr .rev) (fun _ x=>decide (x=Y aL)) (.branch id
  (.pop (.inr .rev) (fun _ _=>false) (.push (.inr .cR) (fun _=>aL)
   (.push cM (fun _=>aL) (an .a6)))) (an (.k6 (.aA false))))
 | .k6 pc=>dd ab (dE.aj pc)
 | .comma=>.push (.inr .bQ) (fun _=>.comma) (an .aP)
 | .aP=>et.bB cP (.inr .bQ) .aP .g1
 | .g1=>a9.bR bq .g1 .qN
 | .qN=>a9.bR cM .qN .aK
 | .aA c=>dB (bY c) (.aA c) (.aR c)
 | .aR c=>dW (bY c) (.aR c) (hM c)
 | .ag | .jT=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=.inr .cR
 k₁:=.inr .bQ
 Γ _:=aQ
 Λ:=aN
 main:=.reverse
 σ:=Bool
 initialState:=false
 m:=aj
structure j7 (n k:H) where
 adj:qZ2 n
 p:qZ4 n k
 s:qZ4 n k
 t:H
 db:H
 out:H0
 aU:H0
variable{n k:H}(d:j7 n k)
def fb (v:Z n):=dE.sQ d.adj v d.p d.s d.t d.db d.out d.aU
def ids{n k}(a:qZ4 n k):=al (a.map (fun x=>x.1.val))
def bQ{n k}(a:qZ4 n k):=al (a.map (fun x=>x.2.val))
def dq{n}(b:List (Z n)):=al (b.map Uz)
def dL (v a c:H):qZ1 dE.ah
 | .inl (.inl (.inl .bm))=>bX.aS d.adj
 | .inl (.inl (.inl .aD))=>af n
 | .inl (.inl (.inl .cz))=>af v
 | .inl (.inl (.inl .aO))=>d.out
 | .inl (.inr (.inl (.source false)))=>ids d.p
 | .inl (.inr (.inl (.source true)))=>bQ d.p
 | .inl (.inr (.inr i))=>match i.val with
  | 0=>ids d.s | 1=>bQ d.s | 3=>af d.t | 4=>af d.db | 9=>d.aU | _=>[]
 | .inr .aD=>af k
 | .inr .cP=>af a
 | .inr .gr=>af c
 | _=>[]
def aux (b r i l:H0):qZ1 Aux
 | .cR=>b | .rev=>r | .ids=>i | .bQ=>l
def aa (v a c:H) (b r i l:H0):qZ1 ah:=aq (dL d v a c) (aux b r i l)
lemma p9{x y:qZ1 ah}
 (a:∀ j,x (.inl j)=y (.inl j):=by
  rintro (((s|i)|(r|j))|z)
  · cases s<;>rfl
  · fin_cases i<;>rfl
  · cases r with
   | source b | dY b=>cases b<;>rfl
   | tmp=>rfl
  · fin_cases j<;>rfl
  · cases z<;>rfl)
 (c:∀ j,x (.inr j)=y (.inr j):=by intro j;cases j<;>rfl):
 x=y:=funext fun | .inl j=>a j | .inr j=>c j
lemma BY (a:qZ4 n k):
  eK.f2 (dE.iC a)=ids a:=by
 simp [eK.f2,dE.iC,ids,Td,SI]
lemma BZ (a:qZ4 n k):
  eK.ej (dE.iC a)=bQ a:=by
 simp [eK.ej,dE.iC,bQ,Td,SI]
lemma Kr (v:Z n) (a c:H):
  dE.aa (fb d v) k 0 0 0 a c=dL d v a c:=by
 funext ix
 rcases ix with ((s|i)|(r|j))|z
 · cases s<;>rfl
 · fin_cases i<;>rfl
 · cases r with
  | source b=>cases b<;>first | exact BY d.p | exact BZ d.p
  | dY b=>cases b<;>rfl
  | tmp=>rfl
 · fin_cases j<;>first | rfl | exact BY d.s | exact BZ d.s
 · cases z<;>rfl
private abbrev q (e:aN) (v a c:H) (b r i l:H0):=
 Y (cfg e (aa d v a c b r i l))
abbrev step:=next (Sc aj)
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
private abbrev Run (t:H) (p:aN) (x:qZ1 ah) (q:aN) (y:qZ1 ah):=
 step^[t] (Y (cfg p x))=Y (cfg q y)
lemma rR{t p q x y u v}(h:Run t p x q y)
 (a:x=u:=by exact p9) (b:y=v:=by exact p9):
 Run t p u q v:=a ▸ b ▸ h
lemma NU (b i l:H0):
  step^[b.length+1] (q d .reverse 0 0 0 b [] i l)=q d .aK 0 0 0 [] b.reverse i l:=by
 have h:=et.ks aj (src:=.inr .cR) (dst:=.inr .rev) (by decide)
  .reverse .aK rfl (aa d 0 0 0 b [] i l) b []
 rw [Sj] at h
 exact rR h
lemma C9 (v a c:H) (b r i l e:H0):
 Sb (aa d v a c b r i l) (.inr .cR) e=aa d v a c e r i l:=by exact p9
lemma Dc (v a c:H) (b r i l e:H0):
 Sb (aa d v a c b r i l) (.inr .rev) e=aa d v a c b e i l:=by exact p9
lemma OC (v a c:H) (b r i l e:H0):
 Sb (aa d v a c b r i l) (.inr .bQ) e=aa d v a c b r i e:=by exact p9
lemma OE (v a c x:H) (b r i l:H0):
 Sb (aa d v a c b r i l) cM (af x)=aa d x a c b r i l:=by exact p9
lemma ti (v a c:H) (b r i l:H0) (j:Aux):
 aa d v a c b r i l (.inr j)=aux b r i l j:=rfl
lemma Qg (v a c:H) (b r i l:H0):
 aa d v a c b r i l cM=af v:=rfl
lemma Ht (b r i l:H0):
  step (q d .aK 0 0 0 b (.comma::r) i l)=q d .a6 0 0 0 (.comma::b) r i l:=by
 simp [step,q,next,cfg,Sc,Sd,aj,an,ti,aux,Dc,C9]
lemma Hu (v:H) (b r i l:H0):
  step (q d .a6 v 0 0 b (aL::r) i l)=q d .a6 (v+1) 0 0 (aL::b) r i l:=by
 have h:aL::af v=af (v+1):=by simp [af,Sg]
 simp [step,q,next,cfg,Sc,Sd,aj,an,ti,aux,Qg,Dc,C9,h,OE]
private lemma sg (x v:H) (b r i l:H0) (a:r.head?≠Y aL):
  step^[x+1] (q d .a6 v 0 0 b (af x++r) i l)=
   q d (.k6 (.aA false)) (v+x) 0 0 (af x++b) r i l:=by
 induction x generalizing v b with
 | zero=>
  simp [af,step,q,next,cfg,Sc,Sd,aj,an,ti,aux,a]
 | succ x ih=>
  rw [show af (x+1)++r=aL::(af x++r) by simp [af,Sg],
   Se,Hu,ih]
  rw [show v+1+x=v+(x+1) by omega]
  simp [af,SE,Sh]
def kT (v:Z n):=dE.gJ (dE.cP (fb d v) k)
def cost (v:Z n):=dE.jD (fb d v) (dE.cP (fb d v) k)
def tZ (v:Z n):=dE.ba (fb d v) k
private lemma xq (v:Z n) (b r i l:H0):
  step^[tZ d v] (q d (.k6 (.aA false)) v 0 0 b r i l)=q d .comma v (kT d v) (cost d v) b r i l:=by
 have c (l:vN) (h:l≠.ag):aj (ab l)=dd ab (dE.aj l):=by
  cases l<;>first | rfl | contradiction
 let h:=dV.j5 ab (aux b r i l) dE.aj aj
  .ag rfl c _ _ rfl (dE.IT (fb d v) k)
 have a:=h.evals_in_steps
 change step^[tZ d v] (Y (cfg (.k6 (.aA false))
   (aq (dE.aa (fb d v) k 0 0 0 0 0) (aux b r i l))))=
  Y (cfg .comma (aq (dE.aa (fb d v) k 0 0 0 (kT d v) (cost d v)) (aux b r i l))) at a
 simpa only [Kr,aa,q] using a
lemma KS (v a c:H) (b r i l:H0):
  step^[1+(a+1)] (q d .comma v a c b r i l)=q d .g1 v 0 c b r i (a0 a++l):=by
 let s:=aa d v a c b r i (.comma::l)
 have e:step^[1] (q d .comma v a c b r i l)=Y (cfg .aP s):=by
  simp [step,q,next,cfg,Sc,Sd,aj,an,ti,aux,s,OC]
 have h:=et.ks aj (src:=cP) (dst:=.inr .bQ) (by decide)
  .aP .g1 rfl s (af a) (.comma::l)
 rw [show (af a).reverse=af a by simp [af],show (af a).length=a by simp [af]] at h
 simp only [a0,Sh,SV]
 exact seq e (rR h)
lemma FX (v c:H) (b r i l:H0):
  step^[(c+1)+(v+1)] (q d .g1 v 0 c b r i l)=q d .aK 0 0 0 b r i l:=by
 have h₁:=a9.da aj bq .g1 .qN rfl (aa d v 0 c b r i l)
 have h₂:=a9.da aj cM .qN .aK rfl (aa d v 0 0 b r i l)
 change Run ((af c).length+1) _ _ _ _ at h₁
 change Run ((af v).length+1) _ _ _ _ at h₂
 rw [show (af c).length=c by simp [af]] at h₁
 rw [show (af v).length=v by simp [af]] at h₂
 exact seq (rR (v:=aa d v 0 0 b r i l) h₁) (rR h₂)
lemma zU (a:List (Z n)) (v:Z n):
 dq (a++[v])=dq a++a0 v.val:=by simp [dq]
lemma CK (x:H):(a0 x).reverse=.comma::af x:=by simp [a0,af]
lemma Qq (a:List (Z n)):(dq a).reverse.head?≠Y aL:=by
 induction a using UF with
 | nil=>simp [dq]
 | append_singleton a v _=>simp [zU,Tp,CK,aL]
def ej (a:List (Z n)):=al (a.map (kT d))
def p6 (v:Z n):=1+(v.val+1)+tZ d v+(1+(kT d v+1))+((cost d v+1)+(v.val+1))
def cQ (a:List (Z n)):=(a.map (p6 d)).sum+1
private lemma y3 (v:Z n) (b r i l:H0) (f:r.head?≠Y aL):
  step^[p6 d v] (q d .aK 0 0 0 b (.comma::(af v.val++r)) i l)=
  q d .aK 0 0 0 (a0 v.val++b) r i (a0 (kT d v)++l):=by
 have a:step^[1] (q d .aK 0 0 0 b (.comma::(af v.val++r)) i l)=
   q d .a6 0 0 0 (.comma::b) (af v.val++r) i l:=Ht d b (af v.val++r) i l
 have c:=sg d v.val 0 (.comma::b) r i l f
 have e:af v.val++(.comma::b)=a0 v.val++b:=by simp [a0,Sh]
 rw [Si,e] at c
 have g:=xq d v (a0 v.val++b) r i l
 exact seq (seq (seq (seq a c) g) (KS d v (kT d v) (cost d v) (a0 v.val++b) r i l))
  (FX d v (cost d v) (a0 v.val++b) r i (a0 (kT d v)++l))
private lemma aF (a:List (Z n)) (b i l:H0):
  step^[cQ d a] (q d .aK 0 0 0 b (dq a).reverse i l)=
  q d (.aA .ids) 0 0 0 (dq a++b) [] i (ej d a++l):=by
 induction a using UF generalizing b i l with
 | nil=>rfl
 | append_singleton a v ih=>
  have c:=y3 d v b (dq a).reverse i l (Qq a)
  have e:=ih (a0 v.val++b) i (a0 (kT d v)++l)
  have f:cQ d (a++[v])=p6 d v+cQ d a:=by simp [cQ];omega
  rw [f,zU,Tp,CK]
  simpa [ej,Sh,bJ.oa] using seq c e
lemma Pu (a:List (Z n)) (i l:H0):
  step^[(dq a).length+1+cQ d a] (q d .reverse 0 0 0 (dq a) [] i l)=
   q d (.aA .ids) 0 0 0 (dq a) [] i (ej d a++l):=by
 have h:=seq (NU d (dq a) i l) (aF d a [] i l)
 simpa only [Sj] using h
def xh (c:fP) (b:H0):=match c with
 | .ids=>b | .lZ=>ids d.p | .l0=>bQ d.p
def Hj (c:fP) (i l:H0):=match c with
 | .ids | .lZ=>i | .l0=>l
private def gg (c:fP) (b i l:H0):=match c with
 | .ids=>aa d 0 0 0 b [] (b++i) l
 | .lZ=>aa d 0 0 0 b [] (ids d.p++i) l
 | .l0=>aa d 0 0 0 b [] i (bQ d.p++l)
private lemma hY (c:fP) (b i l:H0):
  step^[2*(xh d c b).length+2] (q d (.aA c) 0 0 0 b [] i l)=
   Y (cfg (hM c) (gg d c b i l)):=by
 let s:=aa d 0 0 0 b [] i l
 have h:=eI aj (bY c) (.aA c) (.aR c) (hM c) rfl rfl s
  (xh d c b) (Hj c i l)
 cases c<;>exact rR h
def ba (a:List (Z n)):=
 (dq a).length+1+cQ d a+(2*(dq a).length+2)+(2*(ids d.p).length+2)+(2*(bQ d.p).length+2)
lemma EA (a:List (Z n)) (i l:H0):
  (next (Sc aj))^[ba d a] (Y (cfg .reverse (aa d 0 0 0 (dq a) [] i l)))=
   Y (cfg .ag (aa d 0 0 0 (dq a) [] (ids d.p++dq a++i) (bQ d.p++ej d a++l))):=by
 let b:=dq a
 let w:=ej d a++l
 have h:=seq (seq (seq (Pu d a i l) (hY d .ids b i w))
  (hY d .lZ b (b++i) w)) (hY d .l0 b (ids d.p++(b++i)) w)
 simpa only [gg,xh,hM,ba,b,w,Sh] using h
def eQ [NeZero k] (a:List (Z n)):=a.map (tag (ia d.adj d.t d.p d.db d.s))
lemma z5 [NeZero k] (v:Z n):
  kT d v=(ia d.adj d.t d.p d.db d.s v:H):=
 dE.L1 d.adj v d.p d.s d.t d.db d.out d.aU
lemma Dx [NeZero k] (a:List (Z n)):
  ids (eQ d a)=dq a∧bQ (eQ d a)=ej d a:=by
 have b:=funext (z5 d)
 simp only [ids,bQ,eQ,dq,ej,Td,SI,tag,b,and_self]
lemma P9 [NeZero k] (a:List (Z n)) (i l:H0):
  (next (Sc aj))^[ba d a] (Y (cfg .reverse (aa d 0 0 0 (dq a) [] i l)))=
   Y (cfg .ag (aa d 0 0 0 (dq a) [] (ids (d.p++eQ d a)++i) (bQ (d.p++eQ d a)++l))):=by
 have h₁:ids (d.p++eQ d a)=ids d.p++dq a:=by
  rw [<-(Dx d a).1];simp [ids]
 have h₂:bQ (d.p++eQ d a)=bQ d.p++ej d a:=by
  rw [<-(Dx d a).2];simp [bQ]
 rw [h₁,h₂]
 exact EA d a i l
def kr:=d.t^2*d.p.length+d.db*d.s.length
def rY (v:qZ4 n k):=4*((ids v).length+(bQ v).length)+v.length*(5*n^2+6*n+2*k+5)+5
def vu:=
 let w:=rY (k:=k) d.p+rY (k:=k) d.s+
  eg.oS d.t d.db d.p.length d.s.length
 2*k+2+k*(w+4*kr d+3*k+10+1)+(k+2)
lemma IS (v:Z n):dE.bF (fb d v) k=vu d:=by
 simp only [dE.bF,dE.r2,dE.kr,
  eg.bF,eg.u9,eK.bF,
  eg.lY,d0.fb,dE.sQ,vu,
  rY,kr,dE.iC,Th,
  eK.f2,eK.ej,ids,bQ,Td,SI]
lemma GM (v:Z n):cost d v<=kr d:=by
 unfold cost dE.jD
 cases hb:dE.cP (fb d v) k with
 | none=>exact TX _
 | some a=>
  have h:=dQ.C5 d.adj d.t (dE.iC d.p) d.db
   (dE.iC d.s) v a
  simpa only [dE.aZ,eg.aZ,fb,dE.sQ,
   dE.iC,Th,kr,Ti,Tx] using h
def kv:=vu d+2*n+k+kr d+6
def bF (a:List (Z n)):=3*(dq a).length+2*((ids d.p).length+(bQ d.p).length)+a.length*kv d+8
lemma d4 [NeZero k] (a:List (Z n)):ba d a<=bF d a:=by
 have b (v:Z n):p6 d v<=kv d:=by
  have c:=dE.d4 (fb d v) k
  rw [IS] at c
  have g:=GM d v
  have h:kT d v<k:=by rw [z5];exact Fin.isLt _
  have e:=v.isLt
  unfold p6 tZ kv
  omega
 have f:(a.map (p6 d)).sum<=a.length*kv d:=by
  induction a with
  | nil=>simp
  | cons x a ih=>
   simp only [SG,Tr,Sl,SF]
   exact le_trans (SJ (b x) ih) (by omega)
 unfold ba bF cQ
 omega
def Qa [NeZero k] (a:List (Z n)) (i l:H0):
  Sa aC.step (cfg .reverse (aa d 0 0 0 (dq a) [] i l))
   (Y (cfg .ag (aa d 0 0 0 (dq a) [] (ids (d.p++eQ d a)++i) (bQ (d.p++eQ d a)++l))))
   (bF d a):=
 ⟨⟨_,P9 d a i l⟩,d4 d a⟩
end d0
end
section
namespace gY
open Turing Computability
open a7 (aQ ay af aL an)
open bf (cfg AddPorts)
open d0 (ids bQ dq)
open lB (cx)
open e7 (cF)
inductive bb where
 | aD | bZ | b8 | jq | bm | out | aU | jd | je | kt | jV | cR | db
 | bc | fc | kD | kE | c8 | hA | jL | cY | aX | tmp | a | b | c | d | e
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aD,.bZ,.b8,.jq,.bm,.out,.aU,.jd,.je,.kt,.jV,.cR,.db,.bc,.fc,.kD,.kE,.c8,.hA,.jL,.cY,.aX,.tmp,.a,.b,.c,.d,.e}
 complete s:=by cases s<;>decide
abbrev zc:=d0.aN
abbrev zf:=hH.ak
abbrev za:=lB.aN
abbrev ES:=d0.ah
abbrev LS:=hH.ah 0
abbrev ah:=bb⊕ES
local instance:DecidableEq ES:=d0.aC.kDecidableEq
local instance:Fintype ES:=d0.aC.kFin
instance:DecidableEq ah:=inferInstanceAs (DecidableEq (bb⊕ES))
instance:Fintype ah:=inferInstanceAs (Fintype (bb⊕ES))
abbrev p (i:bb):ah:=.inl i
def lay:LS ↪ ah where
 toFun
  | .inl .aD=>p .aD | .inl .bZ=>p .bZ | .inl .cM=>p .a | .inl .dG=>p .b
  | .inl .eG=>p .c | .inl .tmp=>p .d | .inl .aU=>p .e
  | .inr i=>![p .cY,p .cR,p .db,p .bc,p .fc] i
 inj':=by decide
def yR:Z 6 ↪ ah:=⟨![p .hA,p .jL,p .a,p .b,p .kD,p .kE],by decide⟩
def Hz (q:ES):ah:=match q with
 | .inl (.inl (.inl (.inl .bm)))=>p .bm
 | .inl (.inl (.inl (.inl .aD)))=>p .aD
 | .inl (.inl (.inl (.inl .aO)))=>p .out
 | .inl (.inl (.inr (.inl (.source false))))=>p .jd
 | .inl (.inl (.inr (.inl (.source true))))=>p .je
 | .inl (.inl (.inr (.inr i)))=>match i.val with
  | 0=>p .kD | 1=>p .kE | 3=>p .b8 | 4=>p .fc | 9=>p .aU | _=>.inr q
 | .inl (.inr .aD)=>p .bZ
 | .inr .cR=>p .cR | .inr .ids=>p .kt | .inr .bQ=>p .jV
 | _=>.inr q
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
def AH:ES ↪ ah:=⟨Hz,by decide⟩
inductive fP where | en | bL | km deriving DecidableEq
instance:Fintype fP where
 elems:={.en,.bL,.km}
 complete s:=by cases s<;>decide
inductive aN where
 | aA (LA:fP) | aR (LA:fP) | aK | kq (l:zf) | nC (l:za)
 | bA (l:zc) | clear (i:Z 8) | cd (lab aR:Bool) | gs | b7 | ag | aD
 deriving DecidableEq,Fintype
def bY (c:fP):AddPorts ah:=match c with
 | .en=>⟨p .c8,p .hA,p .tmp,by decide,by decide,by decide⟩
 | .bL=>⟨p .bZ,p .aX,p .tmp,by decide,by decide,by decide⟩
 | .km=>⟨p .jq,p .jL,p .tmp,by decide,by decide,by decide⟩
def hM:fP->aN | .en=>.aA .bL | .bL=>.aK | .km=>.nC .aK
def lpc:zf->aN | .ag=>.aA .km | q=>.kq q
def cpc:za->aN | .ag=>.bA .reverse | q=>.nC q
def epc:zc->aN | .ag=>.clear 0 | q=>.bA q
def key:Z 8->bb:=![.jd,.je,.cR,.db,.bc,.fc,.kD,.kE]
def eR (i:Z 8):aN:=if h:i.val+1<8 then .clear ⟨i.val+1,h⟩ else .cd false false
def te:Bool->Bool->aN | b,false=>.cd b true | false,true=>.cd true false | true,true=>.gs
def xg (b:Bool):bb:=if b then .jV else .kt
def old (b:Bool):bb:=if b then .je else .jd
def aj:aN->ay ah aN
 | .aA c=>ck.dB (bY c) (.aA c) (.aR c)
 | .aR c=>ck.dW (bY c) (.aR c) (hM c)
 | .aK=>.pop (p .aX) (fun _ s=>s.isSome) (.branch id (an (.kq .ao)) (an .b7))
 | .kq q=>cm.bd lay lpc (hH.aj 0 q)
 | .nC q=>cm.bd yR cpc (lB.aj q)
 | .bA q=>cm.bd AH epc (d0.aj q)
 | .clear i=>a9.bR (p (key i)) (.clear i) (eR i)
 | .cd lab aR=>et.bB (if aR then p .tmp else p (xg lab))
  (if aR then p (old lab) else p .tmp) (.cd lab aR) (te lab aR)
 | .gs=>.push (p .cY) (fun _=>aL) (an .aK)
 | .b7=>a9.bR (p .cY) .b7 .ag
 | .ag=>.halt
 | .aD=>nk.vy (p .aD) .ag (.aA .en)
def aC:FinTM2 where
 K:=ah
 k₀:=p .c8
 k₁:=p .je
 Γ _:=aQ
 Λ:=aN
 main:=.aD
 σ:=Bool
 initialState:=false
 m:=aj
structure cb (n k:H) where
 adj:qZ2 n
 t:H
 c8:cx
 out:cx:=[]
 aU:cx:=[]
structure cn where
 jd:cx:=[]
 je:cx:=[]
 kt:cx:=[]
 jV:cx:=[]
 cR:cx:=[]
 db:cx:=[]
 kD:cx:=[]
 kE:cx:=[]
 hA:cx:=[]
 tmp:cx:=[]
 bc:H:=0
 fc:H:=0
 jL:H:=0
 cY:H:=0
 aX:H:=0
variable{n k:H}(d:cb n k)
def aa (x:cn):ah->cx
 | .inr _=>[]
 | .inl s=>match s with
  | .aD=>af n | .bZ=>af k | .b8=>af d.t | .jq=>af (d.t^2)
  | .bm=>bX.aS d.adj | .c8=>d.c8 | .out=>d.out | .aU=>d.aU
  | .jd=>x.jd | .je=>x.je | .kt=>x.kt | .jV=>x.jV | .cR=>x.cR | .db=>x.db
  | .kD=>x.kD | .kE=>x.kE | .hA=>x.hA | .tmp=>x.tmp
  | .bc=>af x.bc | .fc=>af x.fc | .jL=>af x.jL | .cY=>af x.cY | .aX=>af x.aX | _=>[]
abbrev Run (a:aN) (x:cn) (b:aN) (y:cn) (T:H):=
 Sa aC.step (cfg a (aa d x)) (Y (cfg b (aa d y))) T
def a4{a b c x y z s t}(h:Run d a x b y s) (g:Run d b y c z t):Run d a x c z (s+t):=by
 rw [Sk]
 exact Sp aC.step s t _ _ _ h g
def p8{a b x y s t}(h:Run d a x b y s) (c:s<=t):Run d a x b y t:=
 {h with steps_le_m:=h.steps_le_m.trans c}
def xt:Run d .aD {} (if n=0 then .ag else .aA .en) {} 1:=
 ⟨⟨1,nk.DH aj (p .aD) .aD .ag (.aA .en) rfl n (aa d {}) rfl⟩,le_rfl⟩
def h7 (w:cF n k):=dw.aE (fp.dM w)
def d5 (pfx:cF n k) (j aX:H) (p4:cx):cn:=
 {jd:=ids pfx,je:=bQ pfx,cY:=j,aX:=aX,hA:=p4}
def fy (x:cn) (b f:List (Z n)):cn:=
 {x with cR:=dq b,db:=dq f,bc:=b.length,fc:=f.length}
def sC (x:cn) (w:cF n k) (a:cx):cn:=
 {x with jL:=0,hA:=a,kD:=ids w,kE:=bQ w}
def eQ (x:cn) (w:cF n k):cn:={x with kt:=ids w,jV:=bQ w}
def gg (c:fP) (x:cn):cn:=match c with
 | .en=>{x with hA:=d.c8}| .bL=>{x with aX:=k}| .km=>{x with jL:=d.t^2}
def source (c:fP):cx:=match c with
 | .en=>d.c8 | .bL=>af k | .km=>af (d.t^2)
def wP (c:fP) (x:cn) (dst:aa d x (bY c).dst=[]) (e:x.tmp=[]):
  Run d (.aA c) x (hM c) (gg d c x) (2*(source d c).length+2):=by
 have h:=ck.eI aj (bY c) (.aA c) (.aR c) (hM c)
  rfl rfl (aa d x) (source d c) []
 have a:(bY c).aq (aa d x) (source d c) [] []=aa d x:=by
  funext i;cases c<;>rcases i with j|j<;>first | rfl | cases j<;>first | rfl | exact dst.symm | exact e.symm
 have b:(bY c).aq (aa d x) (source d c) (source d c) []=aa d (gg d c x):=by
  funext i;cases c<;>rcases i with j|j<;>first | rfl | cases j<;>first | rfl | exact e.symm
 rw [Sj,a,b] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def IC (b:0<k) (j:Z k) (x:cn) (c:x.cY=j)
  (e:x.cR=[]) (f:x.db=[]) (m:x.bc=0) (g:x.fc=0):
  Run d (.kq .ao) x (.aA .km) (fy x (f7.cR n b j)
   (oH.db n b j)) (hH.bF n k j):=by
  let a : hH.Input                       0 := ⟨n,k,j,Ta⟩
  have h := hH.KW                                   a {}
  rw [oH.EC                                 n b j,oH.Iz                                  n b j] at h
  apply cm.run                          lay lpc (hH.aj                            0) aj      .ao    .ag   rfl
    (fun l hl => by cases l <;> first | rfl | contradiction) false false _ _ _ _ ?_ ?_ ?_ h
  · intro i; fin_cases i <;> first | rfl | exact e | exact f | exact congrArg af    c | exact congrArg af    m | exact congrArg af    g
  · intro i; fin_cases i <;> first | rfl | exact congrArg af    c | simp [lay,p,aa,fy,hH.aa,
      fm.aa,hH.ai,hH.il,dq,a];                                                                                       rfl
  · intro i off; rcases i with s|s
    · cases s <;> first | rfl | exact (off (.inr 1) rfl).elim | exact (off (.inr 2) rfl).elim |
        exact (off (.inr 3) rfl).elim | exact (off (.inr 4) rfl).elim
    · rfl
def nC (x:cn) (w:cF n k) (f:d.t^2<=w.length) (b:x.hA=h7 w) (e:x.jL=d.t^2)
  (c:x.kD=[]) (a:x.kE=[]):
  Run d (.nC .aK) x (.bA .reverse) (sC x (w.take (d.t^2)) (h7 (w.drop (d.t^2))))
      ((2*(n+k)+1)*d.t^2+3) := by
  apply nk.Ff yR cpc aj
    (fun l h => by cases l <;> first | rfl | contradiction) w (d.t^2) f [] (fun _ => [])
  · intro i; fin_cases i <;> first | rfl | (change x.hA=h7 w++[]; simpa using b) | exact congrArg af e | exact c | exact a
  · intro i; fin_cases i <;> first | rfl | simp [yR,p,aa,sC,h7,lB.aa,ids,bQ]
  · intro i off; rcases i with s|s
    · cases s <;> first | rfl | exact (off 0 rfl).elim | exact (off 1 rfl).elim | exact (off 4 rfl).elim | exact (off 5 rfl).elim
    · rfl
def iV (a c:cF n k) (b:H):d0.j7 n k:=
 ⟨d.adj,a,c,d.t,b,d.out,d.aU⟩
def bA [NeZero k] (a e:cF n k) (b f:List (Z n)) (j m:H) (g:cx):
  let c:=iV d a e f.length
  let x:=sC (fy (d5 a j m g) b f) e g
  Run d (.bA .reverse) x (.clear 0) (eQ x (a++d0.eQ c b))
   (d0.bF c b):=by
  have h := d0.Qa (iV d a e f.length) b [] []
  simp only [Sj] at h
  apply cm.run AH epc d0.aj aj .reverse .ag rfl
    (fun l h => by cases l <;> first | rfl | contradiction) false false _ _ _ _ ?_ ?_ ?_ h
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i off; rcases i with s|s
    · cases s <;> first | rfl | exact (off (.inr .ids) rfl).elim | exact (off (.inr .bQ) rfl).elim
    · rfl
end gY
end
section
namespace kb
open Computability Turing
open a7 (aQ ay aL af an)
open bf (AddPorts c1 cfg)
open dw (bC aE a0)
open b3 (next bI)
inductive ak where
 | eS | aA | c4 | bE | aF | aJ | ed | pG deriving DecidableEq
instance:Fintype ak where
 elems:={.eS,.aA,.c4,.bE,.aF,.aJ,.ed,.pG}
 complete x:=by cases x<;>simp
variable{K L:Type}[DecidableEq K]
def ax (p:c1 K) (a:ak->L):ak->ay K L
 | .eS=>.peek p.src (fun _ s=>s.isSome) (.branch id
  (.peek p.ee (fun _ s=>s.isSome) (.branch id (an (a .aA)) (an (a .pG))))
  (an (a .ed)))
 | .aA=>bf.cJ p.toAddPorts (a .aA) (a .c4)
 | .c4=>cy.bB p.tmp p.src (a .c4) (a .bE)
 | .bE=>.pop p.dst (fun _ s=>s.isSome) (.branch id
  (.push p.aU (fun _=>.comma) (.pop p.ee (fun _ _=>false)
   (.push p.tmp (fun _=>aL) (an (a .aF))))) (an (a .ed)))
 | .aF=>.pop p.ee (fun _ s=>s.isSome) (.branch id
  (.push p.tmp (fun _=>aL) (.push p.aU (fun _=>.bit false) (an (a .aF))))
  (an (a .aJ)))
 | .aJ=>cy.bB p.tmp p.ee (a .aJ) (a .bE)
 | .ed | .pG=>.halt
def cI (M:L->ay K L) (p:c1 K) (a:ak->L):=
 ∀ q,q≠.ed->q≠.pG->M (a q)=ax p a q
def qc (d b:H):List bC:=SK d ⟨0,b-1⟩
def d8 (d b:H):Bool:=decide (d=0∨0<b)
def result (d b:H) (a:H0):=
 if d8 d b then aE (qc d b)++a else a
def rd (d b:H):=if d8 d b then ak.ed else .pG
def ba (d b:H):=if d=0∨b=0 then 1 else d*(2*b+2)+2*d+4
@[simp] private lemma RO (p:c1 K) (f x a t n s):p.aq f x a t n s p.src=x:=
 by simp [c1.aq]
@[simp] private lemma QC (p:c1 K) (f x a t n s):p.aq f x a t n s p.dst=a:=
 by simp [c1.aq]
@[simp] private lemma RT (p:c1 K) (f x a t n s):p.aq f x a t n s p.tmp=t:=
 by simp [c1.aq]
@[simp] private lemma RP (p:c1 K) (f x a t n s v):
 Sb (p.aq f x a t n s) p.src v=p.aq f v a t n s:=by simp [c1.aq]
@[simp] private lemma QD (p:c1 K) (f x a t n s v):
 Sb (p.aq f x a t n s) p.dst v=p.aq f x v t n s:=by simp [c1.aq]
@[simp] private lemma RU (p:c1 K) (f x a t n s v):
 Sb (p.aq f x a t n s) p.tmp v=p.aq f x a v n s:=by simp [c1.aq]
variable (M:L->ay K L) (p:c1 K) (ab:ak->L) (ok:cI M p ab)
 (base:qZ1 K)
private def q (l:ak) (d f s b:H) (a:H0):=
 Y (cfg (ab l) (p.aq base (af d) (af f) (af s) (af b) a))
private lemma a4{A:Type*}{f:A->A}{x y z:A}{a b:H}
  (d:f^[a] x=y) (c:f^[b] y=z):f^[a+b] x=z:=by
 rw [Sk a b,Sf,d,c]
include ok in
private lemma kH (d f s b:H) (c:H0):
  (next (Sc M))^[b+1] (q p ab base .aF d f s b c)=
   q p ab base .aJ d f (s+b) 0 (SK b (.bit false)++c):=by
 have e (a r:H) (w:H0):
   next (Sc M) (q p ab base .aF d f a (r+1) w)=q p ab base .aF d f (a+1) r (.bit false::w):=by
  simp [q,cfg,next,Sc,ok .aF (by decide) (by decide),ax,Sd,an,af,Sg]
 induction b generalizing s c with
 | zero=>simp [q,cfg,next,Sc,ok .aF (by decide) (by decide),ax,Sd,an,af]
 | succ b ih=>
  rw [Se,e,ih]
  simp [SE,Sh,show s+1+b=s+(b+1) by omega]
include ok in
lemma NO (d f s b:H) (c:H0):
  (next (Sc M))^[s+1] (q p ab base .aJ d f s b c)=q p ab base .bE d f 0 (b+s) c:=by
 have e (r a:H):next (Sc M) (q p ab base .aJ d f (r+1) a c)=
   q p ab base .aJ d f r (a+1) c:=by
  simp [q,cfg,next,Sc,ok .aJ (by decide) (by decide),ax,cy.bB,
   a7.de,Sd,an,af,Sg]
 induction s generalizing b with
 | zero=>simp [q,cfg,next,Sc,ok .aJ (by decide) (by decide),ax,cy.bB,
   a7.de,Sd,an,af]
 | succ s ih=>rw [Se,e,ih,show b+1+s=b+(s+1) by omega]
include ok in
lemma q8 (d c r:H) (b:H0):
  (next (Sc M))^[c*(2*(r+1)+2)+1] (q p ab base .bE d c 0 (r+1) b)=
   q p ab base .ed d 0 0 (r+1) (aE (qc c (r+1))++b):=by
 have e (f:H) (w:H0):(next (Sc M))^[1] (q p ab base .bE d (f+1) 0 (r+1) w)=
   q p ab base .aF d f 1 r (.comma::w):=by
  simp [q,cfg,next,Sc,ok .bE (by decide) (by decide),ax,Sd,an,af,Sg]
 induction c generalizing b with
 | zero=>simp [q,cfg,next,Sc,ok .bE (by decide) (by decide),ax,Sd,an,af,aE,qc]
 | succ f ih=>
  have h:=a4 (e f b) (kH M p ab ok base d f 1 r (.comma::b))
  rw [show 1+r=r+1 by omega] at h
  have g:=NO M p ab ok base d f (r+1) 0 (SK r (.bit false)++.comma::b)
  rw [Si] at g
  have a:=a4 (a4 h g) (ih _)
  have i:1+(r+1)+(r+1+1)+(f*(2*(r+1)+2)+1)=(f+1)*(2*(r+1)+2)+1:=by ring
  rw [i] at a
  simpa [qc,SE,aE,a0,af,Sh] using a
include ok in
lemma rx (d b:H) (a:H0):
  (next (Sc M))^[ba d b]
   (Y (cfg (ab .eS) (p.aq base (af d) [] [] (af b) a)))=
   Y (cfg (ab (rd d b)) (p.aq base (af d) [] [] (af b) (result d b a))):=by
 cases d with
 | zero=>
  simp [ba,rd,result,d8,qc,aE,cfg,next,Sc,ok .eS (by decide) (by decide),
   ax,Sd,an,af]
 | succ d=>
  cases b with
  | zero=>
   simp [ba,rd,result,d8,cfg,next,Sc,ok .eS (by decide) (by decide),ax,Sd,an,
    af,Sg]
  | succ b=>
   have first:(next (Sc M))^[1] (q p ab base .eS (d+1) 0 0 (b+1) a)=
     q p ab base .aA (d+1) 0 0 (b+1) a:=by
    simp [q,cfg,next,Sc,ok .eS (by decide) (by decide),ax,Sd,an,af,Sg]
   have c:(next (Sc M))^[2*(d+1)+2] (q p ab base .aA (d+1) 0 0 (b+1) a)=
     q p ab base .bE (d+1) (d+1) 0 (b+1) a:=
    bf.hY M p.toAddPorts _ _ _ (ok .aA (by decide) (by decide))
     (ok .c4 (by decide) (by decide)) (bI base p.ee p.aU (af (b+1)) a) (d+1)
   have h:=a4 (a4 first c) (q8 M p ab ok base (d+1) (d+1) b a)
   have e:1+(2*(d+1)+2)+((d+1)*(2*(b+1)+2)+1)=ba (d+1) (b+1):=by simp [ba];ring
   rw [e] at h
   simpa [q,rd,result,d8,af] using h
end kb
end
section
namespace mm
open Computability Turing
open a7 (aQ ay)
open bf (cfg)
open bJ (al)
open c3 (ah ak aj aC aa c5)
open ch (aB bS)
open ni (f3)
open jw (cZ)
open b3 (next)
variable{n k:H}
def fk (a:qZ4 n k):qZ5:=a.map (fun x=>x.2.val)
lemma vr (a:qZ4 n k) (b:a.map Tf=Sr n):
 (fk a).length=n:=by simpa only [fk,Th,List.length_finRange] using congrArg Vr b
lemma jZ (a:qZ4 n k) (b:a.map Tf=Sr n):
  (al (fk a)).length<=n*k:=by
 have c (x) (hx:x∈fk a):x<k:=by
  obtain⟨z,_,rfl⟩:=List.mem_map.mp hx
  exact z.2.isLt
 simpa only [vr a b] using b0.jZ (fk a) k c
lemma Qf [NeZero k] (a:qZ4 n k) (b:a.map Tf=Sr n) (v:Z n):
  bS (fk a) v.val=(f3 a v).val:=by
 have d:=ni.Dw a (b ▸ TW n)
 rw [b] at d
 have c:=congrArg fk d
 simp only [fk,Td] at c
 rw [fk,<-c]
 simp [bS,v.isLt,kM.tag]
lemma M8 (a:Z n->Z k):
  bV.lj (fun v=>(a v).val)=cZ a:=by
 let w:=fun v:Z n=>(a v).val
 have b (u v:Z n):bV.lj w u<bV.lj w v↔cZ a u<cZ a v:=by
  let e:=((bV.nU w).orderIsoOfFin (bV.tw w)).symm
  rw [jw.uK]
  change e (bV.nT w u)<e (bV.nT w v)↔_
  rw [e.lt_iff_lt]
  change toLex (w u,u)<toLex (w v,v)↔_
  simp only [Uy,w,TB,Fin.val_inj]
 apply Equiv.ext
 intro v
 apply Ty
 rw [OMA.oz.n9,
  OMA.oz.n9]
 apply congrArg Finset.card
 ext u
 simp only [SY,SA,true_and]
 exact b u v
lemma Qk [NeZero k] (a:qZ4 n k) (b:a.map Tf=Sr n):
  dI.lu (fk a).length (bS (fk a))=aB (cZ (f3 a)):=by
 rw [vr a b,dI.DG]
 have c:(fun v:Z n=>bS (fk a) v.val)=fun v=>(f3 a v).val:=
  funext (Qf a b)
 rw [c,M8]
def bF (n k:H):=(8*k+2)*n^3+7*n^2+8*n+3
lemma d4 (a:qZ4 n k) (b:a.map Tf=Sr n):
  c5 (fk a)<=bF n k:=by
  have h := c3.h8 (fk a)
  rw [vr a b] at h
  refine h.trans ?_
  calc c3.bF n (al (fk a)).length <= c3.bF n (n*k) := by
          unfold c3.bF
          gcongr
          exact jZ a b
       _ = bF n k := by unfold c3.bF bF; ring
lemma KT [NeZero k]{m:H}(a:qZ4 n k) (c:a.map Tf=Sr n)
  (b:qZ1 (ah m)) (d:H0):
  (next (aC m).step)^[c5 (fk a)] (Y (cfg (.bG .ao) (aa (fk a) b 0 0 0 d)))=
   Y (cfg (.bG .ag) (aa (fk a) b 0 0 0 (al (aB (cZ (f3 a)))++d))):=by
 rw [<-Qk a c]
 exact c3.uL _ b d
def KU [NeZero k]{m:H}(a:qZ4 n k) (c:a.map Tf=Sr n)
  (b:qZ1 (ah m)) (d:H0):
  Sa (aC m).step (cfg (.bG .ao) (aa (fk a) b 0 0 0 d))
   (Y (cfg (.bG .ag) (aa (fk a) b 0 0 0 (al (aB (cZ (f3 a)))++d)))) (bF n k):=
 ⟨⟨_,KT a c b d⟩,d4 a c⟩
def Fd [NeZero k]{m:H}{K L:Type}[DecidableEq K] (d:ah m ↪ K) (c:ak->L)
  (M:L->ay K L) (g:∀ q,q≠.bG .ag->M (c q)=cm.bd d c (aj m q))
  (b:qZ4 n k) (e:b.map Tf=Sr n)
  (a:qZ1 (ah m)) (f:H0) (x y:qZ1 K)
  (o:∀ i,x (d i)=aa (fk b) a 0 0 0 f i)
  (h:∀ i,y (d i)=aa (fk b) a 0 0 0 (al (aB (cZ (f3 b)))++f) i)
  (l:∀ i,(∀ j,d j≠i)->y i=x i):
  Sa (Sc M) (cfg (c (.bG .ao)) x) (Y (cfg (c (.bG .ag)) y)) (bF n k):=
 cm.run d c (aj m) M (.bG .ao) (.bG .ag) rfl g false false _ _ x y o h l
  (KU b e a f)
end mm
end
section
namespace zx
open a7 (aQ)
open bJ (al)
open c3 (ah aC aa)
open bf (cfg)
open ch (aB)
open e7 (cF bA b2)
open f7 (bL)
open mm (fk)
variable{n k:H}[NeZero k] (adj:qZ2 n) (t:H) (hk:0<k) (w:cF n k)
lemma Ep:(bA adj t [] w (bL n hk)).map Tf=Sr n:=
 (e7.AJ adj t [] w _).trans (f7.xe n hk)
end zx
end
section
namespace eb
open Computability Turing
open a7 (aQ ay af)
open bf (cfg AddPorts)
open ck (eI dB dW)
open d3 (eT eW g2)
open a9 (bR da)
open b3 (next)
open bJ (al)
open ch (aB)
abbrev bU (K:Type):=Z 5 ↪ K
inductive aN where
 | compare | aJ (o:Ordering) | fA | kV
 | aE | vz | cost | tL | ag
 deriving DecidableEq,Fintype
variable{K L:Type}[DecidableEq K]
def me (p:bU K):AddPorts K where
 src:=p 0
 dst:=p 2
 tmp:=p 4
 sd:=by simp
 ts:=by simp
 td:=by simp
def fY (p:bU K):AddPorts K where
 src:=p 1
 dst:=p 3
 tmp:=p 4
 sd:=by simp
 ts:=by simp
 td:=by simp
def cq (o:Ordering):aN:=if o=.lt then .fA else .ag
def ax (p:bU K) (a:aN->L):aN->ay K L
 | .compare=>eT (fY p) (a .compare) (fun o=>a (.aJ o))
 | .aJ o=>eW (fY p) (a (.aJ o)) (a (cq o))
 | .fA=>bR (p 2) (a .fA) (a .kV)
 | .kV=>bR (p 3) (a .kV) (a .aE)
 | .aE=>dB (me p) (a .aE) (a .vz)
 | .vz=>dW (me p) (a .vz) (a .cost)
 | .cost=>dB (fY p) (a .cost) (a .tL)
 | .tL=>dW (fY p) (a .tL) (a .ag)
 | .ag=>.halt
def cI (M:L->ay K L) (p:bU K) (a:aN->L):Prop:=
 ∀ s,s≠.ag->M (a s)=ax p a s
def ic (p:bU K) (a:qZ1 K):=
 Sb (Sb a (p 2) (a (p 0))) (p 3) (a (p 1))
def result (p:bU K) (c:qZ1 K) (a b:H):=
 if a<b then ic p c else c
def lS (c d:H0) (a b:H):=
 d.length+2*c.length+b+2*a+6
def mq (c d:H0) (a b:H):=
 2*min a b+2+(if a<b then lS c d a b else 0)
private lemma seq{X:Type*}{f:X->X}{x y z:X}{i j:H}
  (h:f^[i] x=y) (k:f^[j] y=z):f^[i+j] x=z:=by
 rw [Sk i j,Sf,h,k]
lemma Ai (M:L->ay K L) (p:AddPorts K) (f b a:L)
  (k:M f=dB p f b) (g:M b=dW p b a)
  (s:qZ1 K) (n:s p.dst=[]) (m:s p.tmp=[]):
  (next (Sc M))^[2*(s p.src).length+2] (Y (cfg f s))=
   Y (cfg a (Sb s p.dst (s p.src))):=by
 have d (dst:H0):p.aq s (s p.src) dst []=Sb s p.dst dst:=by
  funext i
  by_cases j:i=p.src
  · subst i;simp [Ss p.sd]
  by_cases c:i=p.dst
  · subst i;simp
  by_cases e:i=p.tmp
  · subst i;simp [Ss p.td,m]
  rw [bf.lN _ _ _ _ _ j c e,Ss c]
 have l:p.aq s (s p.src) [] []=s:=by
  rw [d,<-n,SP]
 have h:=eI M p f b a k g s (s p.src) []
 rw [l,Sj,d] at h
 exact h
variable (M:L->ay K L) (p:bU K) (pc:aN->L) (ok:cI M p pc)
 (s:qZ1 K) (a b:H) (ha:s (p 1)=af a) (hb:s (p 3)=af b) (ht:s (p 4)=[])
include ok ha hb ht in
lemma BF :
    (next (Sc M))^[lS (s (p 0)) (s (p 2)) a b] (Y (cfg (pc .fA) s)) =
      Y (cfg (pc .ag) (ic p s)) := by
  let d := Sb s (p 2) []
  let c := Sb d (p 3) []
  let e := Sb c (p 2) (s (p 0))
  have q := da M (p 2) (pc .fA) (pc .kV) (ok _ (by decide)) s
  have j := da M (p 3) (pc .kV) (pc .aE) (ok _ (by decide)) d
  have n : (d (p 3)).length = b := by simp [d,hb,af]
  rw [n] at j
  have t : c (me p).dst = [] := by simp [c,d,me]
  have r : c (me p).tmp = [] := by simp [c,d,me,ht]
  have g := Ai M (me p) (pc .aE) (pc .vz) (pc .cost)
    (ok _ (by decide)) (ok _ (by decide)) c t r
  have v : c (me p).src = s (p 0) := by simp [c,d,me]
  rw [v] at g
  have u : e (fY p).dst = [] := by simp [e,c,d,fY]
  have y : e (fY p).tmp = [] := by simp [e,c,d,fY,ht]
  have f := Ai M (fY p) (pc .cost) (pc .tL) (pc .ag)
    (ok _ (by decide)) (ok _ (by decide)) e u y
  have m : e (fY p).src = s (p 1) := by simp [e,c,d,fY]
  rw [m] at f
  have k : (s (p 1)).length = a := by simp [ha,af]
  rw [k] at f
  have o : Sb e (fY p).dst (s (p 1)) = ic p s := by
    funext i
    by_cases x : i=p 3
    · subst i; simp [fY,ic]
    · by_cases l : i=p 2
      · subst i; simp [e,fY,ic]
      · simp [e,c,d,fY,ic,x,l]
  rw [o] at f
  have h := seq (seq (seq q j) g) f
  have w : (s (p 2)).length+1+(b+1)+(2*(s (p 0)).length+2)+(2*a+2) =
      lS (s (p 0)) (s (p 2)) a b := by unfold lS; omega
  rw [w] at h
  exact h
include ok ha hb ht in
lemma FL:
  (next (Sc M))^[mq (s (p 0)) (s (p 2)) a b] (Y (cfg (pc .compare) s))=
   Y (cfg (pc .ag) (result p s a b)):=by
  have c := g2 M (fY p) (pc .compare) (fun o => pc (.aJ o)) (fun o => pc (cq o))
    (ok _ (by decide)) (fun o => ok _ (by simp)) s a b ha hb ht
  by_cases h : a<b
  · have d : cq (compare a b) = .fA := by simp [cq,Tq,h]
    rw [d] at c
    simpa only [mq,result,if_pos h] using seq c (BF M p pc ok s a b ha hb ht)
  · have d : cq (compare a b) = .ag := by simp [cq,Tq,h]
    rw [d] at c
    simpa only [mq,result,if_neg h,UV] using c
include ok ha hb ht in
def Fc:
 Sa (Sc M) (cfg (pc .fA) s) (Y (cfg (pc .ag) (ic p s)))
  (lS (s (p 0)) (s (p 2)) a b):=⟨⟨_,BF M p pc ok s a b ha hb ht⟩,le_rfl⟩
include ok ha hb ht in
def zZ:
 Sa (Sc M) (cfg (pc .compare) s) (Y (cfg (pc .ag) (result p s a b)))
  (mq (s (p 0)) (s (p 2)) a b):=⟨⟨_,FL M p pc ok s a b ha hb ht⟩,le_rfl⟩
lemma FK{n:H}(d c:qZ3 n){a b:H}(f:a<=n^2) (e:b<=n^2):
  mq (al (aB d)) (al (aB c)) a b<=8*n^2+8:=by
 have h₁:=b0.eC d
 have h₂:=b0.eC c
 have g:=UD a b
 unfold mq lS
 split<;>omega
include ok ha hb ht in
def Fg{n:H}(f e:qZ3 n)
  (i:s (p 0)=al (aB f)) (g:s (p 2)=al (aB e))
  (d:a<=n^2) (c:b<=n^2):
  Sa (Sc M) (cfg (pc .compare) s) (Y (cfg (pc .ag) (result p s a b))) (8*n^2+8):=by
 let h:=zZ M p pc ok s a b ha hb ht
 refine{h with steps_le_m:=h.steps_le_m.trans ?_}
 rw [i,g]
 exact FK f e d c
def ju{α:Type*}(a:α->H) (b c:α):=
 if a c<a b then c else b
lemma zS{α:Type*}(b:α->H) (a d:α) (c:List α):
  iN.cP b a (c++[d])=
   ju b (iN.cP b a c) d:=by
 unfold iN.cP
 change ((a::c++[d]).argmin b).getD a=_
 rw [show a::c++[d]=(a::c)++[d] by rfl,Uc]
 cases h:(a::c).argmin b with
 | none=>simp only [List.argmin_eq_none] at h;contradiction
 | some old=>
  simp only [Tx,ju]
  split<;>rfl
end eb
end
section
namespace e8
open Computability Turing
open a7 (aQ ay af aL an)
open bf (cfg)
open bJ (al)
open ch (aB)
open d0 (ids bQ)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
open ni (f3)
open jw (cZ)
abbrev ah:=b5.bb⊕Z 10
abbrev BA:ah:=.inr 0
abbrev ur:ah:=.inr 1
abbrev b2:ah:=.inr 2
abbrev bo:ah:=.inr 3
abbrev g6:ah:=.inr 4
abbrev NR:ah:=.inr 5
abbrev x0:ah:=.inr 6
abbrev vT:=c3.ak
abbrev vK:=dF.ak
abbrev qi:=eb.aN
def Na:c3.ah 0->ah
 | .inl q=>.inl q | .inr i=>![.inr 7,ur,b2,.inr 8,.inr 9] i
def wS:eJ.ah 0->ah
 | .inl q=>.inl q | .inr i=>![b2,.inr 8,.inr 9,bo] i
def pP:c3.ah 0 ↪ ah:=⟨Na,by decide⟩
def fY:eJ.ah 0 ↪ ah:=⟨wS,by decide⟩
def jR:eb.bU ah:=
 ⟨![b2,bo,g6,NR,(.inl .cD:ah)],by decide⟩
inductive aN where
 | cG (q:vT) | count (q:vK) | nR | cE (q:qi)
 | oZ | tC | kj | kV | ag deriving DecidableEq,Fintype
def uJ:vT->aN | .bG .ag=>.count .ao | q=>.cG q
def tM:vK->aN | .ag=>.nR | q=>.count q
def mR:qi->aN | .ag=>.oZ | q=>.cE q
abbrev aH:=aN.cG (.bG .ao)
def aj:aN->ay ah aN
 | .cG q=>cm.bd pP uJ (c3.aj 0 q)
 | .count q=>cm.bd fY tM (dF.aj 0 q)
 | .nR=>.peek x0 (fun _ x=>x.isSome) (.branch id (an (.cE .compare))
  (.push x0 (fun _=>aL) (an (.cE .fA))))
 | .cE q=>eb.ax jR mR q
 | .oZ=>a9.bR BA .oZ .tC
 | .tC=>a9.bR ur .tC .kj
 | .kj=>a9.bR b2 .kj .kV
 | .kV=>a9.bR bo .kV .ag
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=ur
 k₁:=g6
 Γ _:=aQ
 Λ:=aN
 main:=aH
 σ:=Bool
 initialState:=false
 m:=aj
lemma Ef (q:vT) (h:q≠.bG .ag):aj (uJ q)=
  cm.bd pP uJ (c3.aj 0 q):=by
 cases q with
 | bG q=>cases q<;>first | rfl | contradiction
 | _=>rfl
lemma Ee (q:vK) (h:q≠.ag):aj (tM q)=
  cm.bd fY tM (dF.aj 0 q):=by
 cases q<;>first | rfl | contradiction
lemma zN:eb.cI aj jR mR:=by
 intro q h;cases q<;>first | rfl | contradiction
structure iv where
 aE:H0:=[]
 bo:H:=0
 c9:Bool:=false
structure cn where
 ids:H0:=[]
 bQ:H0:=[]
 cG:H0:=[]
 bo:H:=0
abbrev du{n:H}(r:qZ3 n):=al (aB r)
def yo{n:H}(a:qZ3 n) (v:H):iv:=⟨du a,v,true⟩
def update (a:iv) (w:H0) (v:H):iv:=
 if a.c9∧a.bo<=v then a else⟨w,v,true⟩
structure cb (n:H) where
 adj:qZ2 n
 out:H0:=[]
variable{n:H}(d:cb n)
def IQ:qZ1 b5.bb
 | .bm=>bX.aS d.adj
 | .aD=>af n
 | .aO=>d.out
 | _=>[]
def aa (a:iv) (w:cn):qZ1 ah
 | .inl q=>IQ d q
 | .inr i=>![w.ids,w.bQ,w.cG,af w.bo,a.aE,af a.bo,if a.c9 then [aL] else [],[],[],[]] i
abbrev Run (c:aN) (a:iv) (x:cn) (a8:aN) (b:iv) (y:cn) (T:H):=
 Sa aC.step (cfg c (aa d a x)) (Y (cfg a8 (aa d b y))) T
def a4{A B C:aN}{a b c:iv}{x y z:cn}{s t:H}(h:Run d A a x B b y s) (j:Run d B b y C c z t):
 Run d A a x C c z (s+t):=by rw [Sk];exact Sp aC.step s t _ _ _ h j
def p8{A B:aN}{a b:iv}{x y:cn}{u v:H}(h:Run d A a x B b y u) (c:u<=v):
 Run d A a x B b y v:={h with steps_le_m:=h.steps_le_m.trans c}
def bq (a : iv) (i l : H0) (b : qZ3 n) :
    let x : cn := ⟨i,l,du b,0⟩
    Run d (.count .ao) a x .nR a {x with bo:=cost d.adj b} (dF.dH n) := by
  have h := dF.wT (m:=0) d.adj b d.out (fun _ => []) 0
  rw [Si (cost d.adj b)] at h
  apply cm.run fY tM (dF.aj 0) aj .ao .ag rfl Ee
    false false _ _ _ _ ?_ ?_ ?_ h
  · intro j; rcases j with q|q
    · cases q <;> rfl
    · fin_cases q <;> rfl
  · intro j; rcases j with q|q
    · cases q <;> rfl
    · fin_cases q <;> rfl
  · intro j off; rcases j with q|q
    · rfl
    · fin_cases q <;> first | rfl | exact Ui (off (.inr 3) rfl)
def nR (a:iv) (w:cn):Run d .nR a w (.cE (if a.c9 then .compare else .fA)) {a with c9:=true} w 1:=by
 rcases a with⟨r,v,c9⟩
 cases c9 with
 | false=>
  have c:Sb (aa d ⟨r,v,false⟩ w) x0 [aL]=aa d ⟨r,v,true⟩ w:=by
   funext j;rcases j with j|j;rfl;fin_cases j<;>rfl
  exact⟨⟨1,congrArg (fun b=>Y (cfg (aN.cE .fA) b)) c⟩,le_rfl⟩
 | true=>exact⟨⟨1,rfl⟩,le_rfl⟩
def rO (a:iv) (w:cn) (m:a.aE.length<=n^2) (l:a.bo<=n^2)
  (o:w.cG.length<=n^2) (k:w.bo<=n^2):
  Run d .nR a w .oZ (update a w.cG w.bo) w (1+(8*n^2+8)):=by
  let c := {a with c9:=true}
  have f : eb.ic jR (aa d c w) = aa d ⟨w.cG,w.bo,true⟩ w := by
    funext j; rcases j with j|j; rfl; fin_cases j <;> rfl
  have g : eb.mq w.cG a.aE w.bo a.bo<=8*n^2+8 := by
    have := UD w.bo a.bo
    unfold eb.mq eb.lS; split <;> omega
  apply a4 d (nR d a w)
  cases hs : a.c9 with
  | false =>
    simp only [hs,SC,false_and,if_false,update]
    have h := eb.Fc aj jR mR zN (aa d c w)
      w.bo a.bo rfl rfl rfl
    rw [f] at h
    refine {h with steps_le_m:= h.steps_le_m.trans ?_}
    change eb.lS w.cG a.aE w.bo a.bo<=8*n^2+8
    unfold eb.lS; omega
  | true =>
    simp only [if_true]
    have h := eb.zZ aj jR mR zN (aa d c w)
      w.bo a.bo rfl rfl rfl
    have i : eb.result jR (aa d c w) w.bo a.bo =
        aa d (update a w.cG w.bo) w := by
      by_cases b : w.bo<a.bo
      · simpa [eb.result,update,hs,b,Nat.not_le.mpr b] using f
      · have e : c=a := by cases a; simp_all [c]
        simp [eb.result,update,hs,b,Uq b,e]
    rw [i] at h
    exact {h with steps_le_m:=h.steps_le_m.trans g}
def wG:List (ah×aN):=[(BA,.oZ),(ur,.tC),(b2,.kj),(bo,.kV)]
lemma FV:a9.kL aj aN.ag wG:=by repeat' constructor
def hQ (a:iv) (w:cn):Run d .oZ a w .ag a {} (w.ids.length+w.bQ.length+w.cG.length+w.bo+4):=by
 have h:=a9.n6 aj .ag wG FV (aa d a w)
 have b:a9.g0 wG (aa d a w)=aa d a {}:=by
  funext j;rw [a9.oW]
  rcases j with q|q
  · cases q<;>rfl
  · fin_cases q<;>rfl
 rw [b] at h
 refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩
 change (w.ids.length+1)+(w.bQ.length+1+((w.cG.length+1)+((af w.bo).length+1+0)))<=_
 simp only [af,Sn];omega
def M7:c3.ah 0->H0
 | .inl .bm=>bX.aS d.adj | .inl .aO=>d.out | _=>[]
def Nb{k:H}[NeZero k] (a:iv) (b:qZ4 n k) (e:b.map Tf=Sr n):
  let w:cn:=⟨ids b,bQ b,[],0⟩
  Run d (.cG (.bG .ao)) a w (.count .ao) a {w with cG:=du (cZ (f3 b))} (mm.bF n k):=by
  have c := mm.vr b e
  apply mm.Fd pP uJ aj Ef b e (M7 d) [] _ _ ?_ ?_ ?_
  · intro q; rcases q with q|i
    · cases q <;> first | rfl | exact congrArg af c.symm
    · fin_cases i <;> rfl
  · intro q; rcases q with q|i
    · cases q <;> first | rfl | exact congrArg af c.symm
    · fin_cases i <;> first | rfl | exact (Sj _).symm
  · intro q off; rcases q with q|i
    · rfl
    · fin_cases i <;> first | rfl | exact Ui (off (.inr 2) rfl)
end e8
end
section
namespace e8
open Computability Turing
open a7 (aQ ay)
open bf (cfg)
open d0 (ids bQ)
open ch (aB)
open bJ (al)
open jw (cZ)
open ni (f3)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
variable{n k:H}(d:cb n)
def iT:Option (qZ3 n)->iv
 | none=>{}
 | some r=>yo r (cost d.adj r)
lemma Fp (a:Option (qZ3 n)) (r:qZ3 n):
  update (iT d a) (du r) (cost d.adj r)=
   iT d (eh.jl (cost d.adj) r a):=by
 cases a with
 | none=>rfl
 | some b=>
  by_cases h:cost d.adj r<cost d.adj b
  · simp [iT,update,yo,eh.jl,h,Nat.not_le.mpr h]
  · simp [iT,update,yo,eh.jl,h,Uq h]
lemma Aj (r:qZ3 n):cost d.adj r<=n^2:=by
 rw [pow_two]
 exact bV.lL _ _
lemma Fq (a:Option (qZ3 n)):
  (iT d a).aE.length<=n^2∧(iT d a).bo<=n^2:=by
 cases a with
 | none=>exact⟨TX _,TX _⟩
 | some r=>exact⟨b0.eC _,Aj _ _⟩
def pY (n k:H):=mm.bF n k+
 dF.dH n+(1+(8*n^2+8))+(3*n^2+n*k+4)
def Of [NeZero k] (b:qZ4 n k) (g:b.map Tf=Sr n)
  (c:Option (qZ3 n)):
  let f:=cZ (f3 b)
  Run d aH (iT d c) {ids:=ids b,bQ:=bQ b} .ag
   (iT d (eh.jl (cost d.adj) f c)) {} (pY n k):=by
 let f:=cZ (f3 b)
 let a:=iT d c
 let w:cn:=⟨ids b,bQ b,du f,cost d.adj f⟩
 have r:=Nb d a b g
 have s:=bq d a (ids b) (bQ b) f
 have i:=b0.eC f
 have m:=Aj d f
 obtain⟨ho,hv⟩:=Fq d c
 have h:=a4 d (a4 d (a4 d r s) (rO d a w ho hv i m)) (hQ d _ w)
 dsimp only
 rw [<-Fp]
 apply p8 d h
 have j:=mm.jZ b g
 have l:b.length=n:=by simpa only [Th,List.length_finRange] using congrArg Vr g
 have o:(ids b).length<=n^2:=by
  have e:=b0.jZ (b.map (fun p=>p.1.val)) n
   (by intro v h;obtain⟨p,_,rfl⟩:=List.mem_map.mp h;exact p.1.isLt)
  simpa only [ids,Th,l,pow_two] using e
 change (bQ b).length<=n*k at j
 dsimp only [w,pY]
 change (al (aB f)).length<=n^2 at i
 change _+(_+_+(al (aB f)).length+_+4)<=_
 omega
def qI [NeZero k]{K L:Type}[DecidableEq K] (e:ah ↪ K) (c:aN->L)
  (M:L->ay K L) (g:∀ q,q≠.ag->M (c q)=cm.bd e c (aj q))
  (a:qZ4 n k) (f:a.map Tf=Sr n)
  (b:Option (qZ3 n)) (x y:qZ1 K)
  (m:∀ i,x (e i)=aa d (iT d b) {ids:=ids a,bQ:=bQ a} i)
  (h:∀ i,y (e i)=aa d (iT d
   (eh.jl (cost d.adj) (cZ (f3 a)) b)) {} i)
  (l:∀ i,(∀ j,e j≠i)->y i=x i):
  Sa (Sc M) (cfg (c aH) x) (Y (cfg (c .ag) y)) (pY n k):=
 cm.run e c aj M aH .ag rfl g false false _ _ x y m h l
  (Of d a f b)
end e8
end
section
namespace gb
open Computability Turing
open a7 (aQ ay af aL)
open bf (cfg AddPorts)
open gY (bb cb cn)
open e7 (cF)
open dw (bC bz aE cT aZ)
open e8 (iT)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev ah:=gY.ah⊕Z 5
abbrev p (s:bb):ah:=.inl (.inl s)
abbrev b2:ah:=.inr 0
abbrev bo:ah:=.inr 1
abbrev g6:ah:=.inr 2
abbrev x6:ah:=.inr 3
abbrev c9:ah:=.inr 4
abbrev vG:=gY.aN
abbrev v3:=e8.aN
abbrev Rad:=dw.aN
def ve:e8.ah->ah
 | .inl .aD=>p .aD | .inl .bm=>p .bm | .inl .aO=>p .out
 | .inl .row=>p .d | .inl .cz=>p .e | .inl .cV=>p .jL
 | .inl .cD=>p .tmp | .inl .kG=>p .cY
 | .inr i=>![p .jd,p .je,b2,bo,g6,x6,c9,p .a,p .b,p .c] i
def oo:e8.ah ↪ ah:=⟨ve,by decide⟩
def uI:AddPorts ah:=⟨p .c8,p .a,p .b,by decide,by decide,by decide⟩
inductive aN where
 | qB (s:vG) | tail (s:v3) | bz (s:Rad)
 | qL | tD | ag deriving DecidableEq,Fintype
abbrev aH:=aN.qB .aD
def th:vG->aN | .ag=>.tail e8.aH | q=>.qB q
def om:v3->aN | .ag=>.bz .aF | q=>.tail q
def yg:Rad->aN | .ag false=>aH | .ag true=>.qL | q=>.bz q
def aj:aN->ay ah aN
 | .qB q=>cm.bd SR th (gY.aj q)
 | .tail q=>cm.bd oo om (e8.aj q)
 | .bz q=>dw.ax uI yg q
 | .qL=>a9.bR (p .c8) .qL .tD
 | .tD=>a9.bR c9 .tD .ag
 | .ag=>.halt
lemma Er (q:vG) (h:q≠.ag):aj (th q)=
  cm.bd SR th (gY.aj q):=by
 cases q<;>first | rfl | contradiction
lemma Pw (q:v3) (h:q≠.ag):aj (om q)=
  cm.bd oo om (e8.aj q):=by
 cases q<;>first | rfl | contradiction
lemma M1:dw.cI aj uI yg:=by
 intro q h
 cases q with
 | ag b=>exact (h b rfl).elim
 | _=>rfl
variable{n k:H}(d:cb n k)
def Dy:e8.cb n:=⟨d.adj,d.out⟩
def aa (a:Option (qZ3 n)) (x:cn):qZ1 ah
 | .inl q=>gY.aa d x q
 | .inr i=>
  let r:=iT (Dy d) a
  ![[],[],r.aE,af r.bo,if r.c9 then [aL] else []] i
def eN (a:List bC):cb n k:={d with c8:=aE a}
lemma aq (b:List bC) (a:Option (qZ3 n)):
  uI.aq (aa d a {}) (aE b) [] []=aa (eN d b) a {}:=by
 funext j
 rcases j with (q|q)|q
 · cases q<;>rfl
 · rfl
 · rfl
abbrev fy (n k:H) [NeZero k]:=f7.bL n (Sm (SS k))
def Py [NeZero k] (w:cF n k) (a:Option (qZ3 n)):
  let b:=e7.bA d.adj d.t [] w (fy n k)
  let c:=e7.b2 d.adj d.t (fy n k) w
  Sa (Sc aj)
   (cfg (.tail e8.aH) (aa d a (gY.d5 b 0 0 [])))
      (Y (cfg (.bz .aF) (aa d (eh.jl (cost d.adj) c a) {}))) (e8.pY n k) := by
  let b := e7.bA d.adj d.t [] w (fy n k)
  apply e8.qI (Dy d) oo om aj Pw b
    (zx.Ep _ _ _ _) a
  · intro j
    rcases j with q|q
    · cases q <;> rfl
    · fin_cases q <;> rfl
  · intro j
    rcases j with q|q
    · cases q <;> rfl
    · fin_cases q <;> rfl
  · intro j off
    rcases j with (q|q)|q
    · cases q <;> first | rfl | exact (off (.inr 0) rfl).elim | exact (off (.inr 1) rfl).elim
    · rfl
    · fin_cases q <;> first | rfl | exact (off (.inr 4) rfl).elim | exact (off (.inr 5) rfl).elim | exact (off (.inr 6) rfl).elim
def pk (r:qZ3 n):qZ1 ah
 | .inl q=>gY.aa ({d with c8:=[]}:cb n k) {} q
 | .inr i=>![[],[],e8.du r,af (cost d.adj r),[]] i
def clean (r:qZ3 n) (a:List bC):
  Sa (Sc aj)
   (cfg aN.qL (aa (eN d a) (Y r) {}))
   (Y (cfg .ag (pk d r))) ((aE a).length+3):=by
 let b:=[(p .c8,aN.qL),(c9,aN.tD)]
 have c:a9.kL aj aN.ag b:=by repeat' constructor
 have h:=a9.n6 aj .ag b c (aa (eN d a) (Y r) {})
 have e:a9.g0 b (aa (eN d a) (Y r) {})=pk d r:=by
  funext j;rw [a9.oW]
  rcases j with (q|q)|q
  · cases q<;>rfl
  · rfl
  · fin_cases q<;>rfl
 rw [e] at h
 refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩
 change (aE a).length+1+(1+1+0)<=(aE a).length+3
 omega
end gb
end
section
namespace gX
open d0 (ids bQ dq)
lemma iJ{n}(a:List (Z n)):(dq a).length<=a.length*n:=by
 simpa [dq] using b0.jZ (a.map Uz) n
  (by intro y hy;obtain⟨v,_,rfl⟩:=List.mem_map.mp hy;exact v.isLt)
lemma lb{n k}(a:qZ4 n k):
  (ids a).length<=a.length*n∧(bQ a).length<=a.length*k:=by
 constructor
 · simpa [ids,dq,Td,SI] using iJ (a.map Tf)
 · simpa [bQ,dq,Td,SI] using iJ (a.map Prod.snd)
def bG{R:Type*}[CommSemiring R] (n k a:R):=4*(a*n+a*k)+a*(5*n^2+6*n+2*k+5)+5
def tS{R:Type*}[CommSemiring R] (n k t:R):=
 let D:=t^2
 let a:=fun (m x:R)=>m*(2*x+4)+2
 let c:=a t n+a t (t*n)+a n D+(n+1)+(t*n+1)+(D+1)
 let b:=D*n+n*D
 let w:=bG n k n+bG n k D+c
 let d:=(2*k+2+k*(w+4*b+3*k+10+1)+(k+2))+2*n+k+b+6
 3*(n*n)+2*(n*n+n*k)+n*d+8
lemma Co{n k}(a:qZ4 n k) (u:H) (h:a.length<=u):
  d0.rY a<=bG n k u:=by
 have i:=(lb a).1.trans (So n h)
 have l:=(lb a).2.trans (So k h)
 unfold d0.rY bG
 gcongr
lemma HB{n k}(c:d0.j7 n k) (b:List (Z n))
  (a:c.p.length<=n) (h:c.db<=n) (e:c.s.length<=c.t^2) (d:b.length<=n):
  d0.bF c b<=tS n k c.t:=by
 have i:=(lb c.p).1.trans (So n a)
 have l:=(lb c.p).2.trans (So k a)
 have m:=(iJ b).trans (So n d)
 have j:=Co c.p n a
 have g:=Co c.s (c.t^2) e
 have f:d0.kr c<=c.t^2*n+n*c.t^2:=by
  unfold d0.kr
  gcongr
 unfold d0.bF d0.kv d0.vu
  eg.oS eg.n0 tS
 dsimp only
 gcongr
def qK{R:Type*}[CommSemiring R] (n k t:R):=n*n+n*k+n*n+n*n+n+n+t^2*n+t^2*k+8
def rP{R:Type*}[CommSemiring R] (n k:R):=(2*(n*n)+2)+(2*(n*k)+2)
def pR{R:Type*}[CommSemiring R] (n k t:R):=
 1+(2*n+3+n*(12*n*k+6*n+2*k+13))+(2*t^2+2)+((2*(n+k)+1)*t^2+3)+tS n k t+(qK n k t+rP n k+1)
def aT{R:Type*}[CommSemiring R] (n k t:R):=
 (2*(k*t^2*(n+k))+2)+(2*k+2)+(k*pR n k t+1)+(k+1)
noncomputable def dt (k t:H):qZ6:=aT TA (SW k) (SW t)
lemma HX (n k t:H):(dt k t).eval n=aT n k t:=by
 simp [dt,aT,pR,tS,qK,rP,bG]
end gX
end
section
namespace zw
open Turing gY
open a7 (aQ af aL)
open bf (cfg)
open b3 (next bI)
open d0 (ids bQ dq)
open lB (cx)
open e7 (cF)
open gX (qK rP)
variable{n k:H}(d:cb n k)
def bK:List (ah×aN):=(Sr 8).map (fun i=>(p (key i),.clear i))
lemma yc:a9.kL aj (.cd false false) bK:=by repeat' constructor
def AK (x:cn):cn:={kt:=x.kt,jV:=x.jV,hA:=x.hA,tmp:=x.tmp,cY:=x.cY,aX:=x.aX,jL:=x.jL}
def z6 (x:cn):=x.jd.length+x.je.length+x.cR.length+x.db.length+x.bc+x.fc+x.kD.length+x.kE.length+8
def hQ (x:cn):Run d (.clear 0) x (.cd false false) (AK x) (z6 x):=by
 have h:=a9.n6 aj (.cd false false) bK yc (aa d x)
 have a:a9.g0 bK (aa d x)=aa d (AK x):=by
  funext i;rw [a9.oW];rcases i with i|i;cases i<;>rfl;rfl
 rw [a] at h
 refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩
 change x.jd.length+1+(x.je.length+1+(x.cR.length+1+(x.db.length+1+
  ((af x.bc).length+1+((af x.fc).length+1+(x.kD.length+1+(x.kE.length+1+0)))))))<=_
 simp only [z6,af,Sn]
 omega
def lW (lab:Bool) (x:cn) (src dst tmp:cx):cn:=
 if lab then{x with jV:=src,je:=dst,tmp:=tmp}else{x with kt:=src,jd:=dst,tmp:=tmp}
def cd (lab:Bool) (x:cn) (w:cx):
  Run d (.cd lab false) (lW lab x w [] []) (te lab true) (lW lab x [] w []) (2*w.length+2):=by
 let base:=aa d (lW lab x [] [] [])
 have fr (a b:cx):bI base (p (xg lab)) (p .tmp) a b=aa d (lW lab x a [] b):=by
  funext i;cases lab<;>rcases i with i|i<;>first | rfl | cases i<;>rfl
 have bk (a b:cx):bI base (p .tmp) (p (old lab)) a b=aa d (lW lab x [] b a):=by
  funext i;cases lab<;>rcases i with i|i<;>first | rfl | cases i<;>rfl
 have h:=et.ks aj (src:=p (xg lab)) (dst:=p .tmp)
  (by cases lab<;>decide) (.cd lab false) (.cd lab true) rfl base w []
 have g:=et.ks aj (src:=p .tmp) (dst:=p (old lab))
  (by cases lab<;>decide) (.cd lab true) (te lab true) rfl base w.reverse []
 rw [Sj,fr,fr] at h
 rw [Sj,SN,SL,bk,bk] at g
 have a:Run d (.cd lab false) (lW lab x w [] []) (.cd lab true) (lW lab x [] [] w.reverse) (w.length+1):=
  ⟨⟨_,h⟩,le_rfl⟩
 have b:Run d (.cd lab true) (lW lab x [] [] w.reverse) (te lab true) (lW lab x [] w []) (w.length+1):=
  ⟨⟨_,g⟩,le_rfl⟩
 exact p8 d (a4 d a b) (by omega)
def MS (u:cF n k) (j aX:H) (ff:cx):
  Run d (.cd false false) {kt:=ids u,jV:=bQ u,cY:=j,aX:=aX,hA:=ff}
   .gs (d5 u j aX ff) ((2*(ids u).length+2)+(2*(bQ u).length+2)):=
 a4 d (cd d false {jV:=bQ u,cY:=j,aX:=aX,hA:=ff} (ids u))
  (cd d true {jd:=ids u,cY:=j,aX:=aX,hA:=ff} (bQ u))
def PH (u:cF n k) (j c:H) (b:cx):
  Run d .gs (d5 u j c b) .aK (d5 u (j+1) c b) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 have h:Sb (aa d (d5 u j c b)) (p .cY) (aL::af j)=
   aa d (d5 u (j+1) c b):=by funext i;rcases i with i|i;cases i<;>rfl;rfl
 exact congrArg (fun a=>Y (cfg aN.aK a)) h
def b7 (u:cF n k) (j:H):Run d .b7 (d5 u j 0 []) .ag (d5 u 0 0 []) (j+1):=by
 have h:=a9.da aj (p .cY) .b7 .ag rfl (aa d (d5 u j 0 []))
 have e:Sb (aa d (d5 u j 0 [])) (p .cY) []=aa d (d5 u 0 0 []):=by
  funext i;rcases i with i|i;cases i<;>rfl;rfl
 rw [e,show (aa d (d5 u j 0 []) (p .cY)).length=j by simp [aa,d5,af]] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def dA (u:cF n k) (j aX:H) (rem:cx):
  Run d .aK (d5 u j aX rem) (if aX=0 then .b7 else .kq .ao) (d5 u j (aX-1) rem) 1:=by
 let base:=fun _:Unit=>aa d (d5 u j 0 rem)
 have fr (f):d1.aq (p .aX) base f ()=aa d (d5 u j f rem):=by
  funext i;rcases i with i|i;cases i<;>rfl;rfl
 refine⟨⟨1,?_⟩,le_rfl⟩
 cases aX with
 | zero=>
  have h:=d1.os aj (p .aX) .aK (.kq .ao) .b7 rfl base ()
  rwa [fr] at h
 | succ f=>
  have h:=d1.ma aj (p .aX) .aK (.kq .ao) .b7 rfl base f ()
  rwa [fr,fr] at h
def eE (c e u:cF n k) (b f:List (Z n)) (j g:H) (a:cx)
  (i:c.length<=n) (o:b.length<=n) (p:f.length<=n) (l:u.length<=n) (m:e.length<=d.t^2):
  let q:=eQ (sC (fy (d5 c j g a) b f) e a) u
  Run d (.clear 0) q .aK (d5 u (j+1) g a) (qK n k d.t+rP n k+1):=by
 let x:=eQ (sC (fy (d5 c j g a) b f) e a) u
 have h:=a4 d (a4 d (hQ d x) (MS d u j g a)) (PH d u j g a)
 apply p8 d h
 have z:=(gX.iJ f).trans (So n p)
 have B:=(gX.iJ b).trans (So n o)
 have y:=(gX.lb c).1.trans (So n i)
 have A:=(gX.lb c).2.trans (So k i)
 have s:=(gX.lb e).1.trans (So n m)
 have r:=(gX.lb e).2.trans (So k m)
 have w:=(gX.lb u).1.trans (So n l)
 have v:=(gX.lb u).2.trans (So k l)
 change (ids c).length+(bQ c).length+(dq b).length+(dq f).length+b.length+f.length+
  (ids e).length+(bQ e).length+8+((2*(ids u).length+2)+(2*(bQ u).length+2))+1<=_
 unfold qK rP
 omega
end zw
end
section
namespace zv
open Turing gY
open zw (dA b7 eE)
open gX (pR aT)
open f7 (bL cR)
open e7 (cF)
open lB (cx)
open bf (cfg)
lemma split{n k}(a:0<k) (j:H) (b:List (Z n)) (f:List (List (Z n)))
  (h:b::f=(bL n a).drop j):
  ∃ i:Z k,i.val=j∧b=cR n a i∧f=(bL n a).drop (j+1):=by
 have c:=congrArg Vr h
 simp only [Sl,List.length_drop,f7.tq] at c
 have d:j<k:=by omega
 have g:j<(bL n a).length:=by simpa [f7.tq] using d
 have e:=(List.cons.inj (h.trans (Tb g)))
 exact⟨⟨j,d⟩,rfl,by simpa [bL] using e.1,e.2⟩
variable{n k:H}[NeZero k] (d:cb n k)
def N2 (j:Z k) (b:List (Z n)) (e:List (List (Z n))) (a w:cF n k)
  (G:b=cR n (Sm (SS k)) j)
  (B:e=(bL n (Sm (SS k))).drop (j.val+1))
  (E:d.t^2<=w.length) (s:a.length+(b::e).flatten.length<=n):
  let c:=iV d a (w.take (d.t^2)) e.flatten.length
  let u:=a++d0.eQ c b
  Run d .aK (d5 a j (e.length+1) (h7 w)) .aK
   (d5 u (j.val+1) e.length (h7 (w.drop (d.t^2)))) (pR n k d.t):=by
 let f:=Sm (SS k)
 let g:=w.take (d.t^2)
 let i:=h7 (w.drop (d.t^2))
 let c:=iV d a g e.flatten.length
 let u:=a++d0.eQ c b
 let x:=d5 a j e.length (h7 w)
 let y:=fy x b e.flatten
 have p:g.length<=d.t^2:=by simp [g,UK]
 have A:=s
 simp only [To,Su] at A
 have m:a.length<=n:=by omega
 have o:b.length<=n:=by omega
 have l:e.flatten.length<=n:=by omega
 have r:u.length<=n:=by simp only [u,d0.eQ,Su,Th];omega
 have D:Run d .aK (d5 a j (e.length+1) (h7 w)) (.kq .ao) x 1:=dA d _ _ _ _
 have q:=IC d f j x rfl rfl rfl rfl rfl
 rw [<-G,show oH.db n f j=e.flatten by rw [oH.db,<-B]] at q
 have C:Run d (.aA .km) y (.nC .aK) (gg d .km y) (2*d.t^2+2):=by
  simpa only [source,hM,a7.af,Sn] using wP d .km y rfl rfl
 have v:=nC d (gg d .km y) w E rfl rfl rfl rfl
 have F:=gY.bA d a g b e.flatten j e.length i
 have H:=eE d a g u b e.flatten j e.length i m o l r p
 have h:=a4 d (a4 d (a4 d (a4 d (a4 d D q) C) v) F) H
 apply p8 d h
 have z:=gX.HB c b m l p o
 have I:hH.bF n k j.val<=2*n+3+n*(12*n*k+6*n+2*k+13):=by
  unfold hH.bF hH.kv
  have:=j.isLt
  gcongr
 unfold pR
 gcongr
 exact z
def vd (f:List (List (Z n))) (e w:cF n k) (j:H)
  (y:f=(bL n (Sm (SS k))).drop j)
  (s:e.length+f.flatten.length<=n) (g:w.length=f.length*d.t^2):
  Run d .aK (d5 e j f.length (h7 w)) .b7
   (d5 (e++e7.bA d.adj d.t e w f) (j+f.length) 0 [])
   (f.length*pR n k d.t+1):=by
 induction f generalizing e w j with
 | nil=>
  have C:w=[]:=List.length_eq_zero_iff.mp (by simpa only [Vi,UI] using g)
  subst w
  simpa only [Vi,e7.bA,Sj,UI,Si,UV,
   eq_self,ite_true,Nat.zero_sub,show h7 ([]:cF n k)=[] by rfl]
   using dA d e j 0 []
 | cons b f ih=>
  have h:=split (Sm (SS k)) j b f y
  have A:j<k:=by obtain⟨i,hi,_,_⟩:=h;exact hi ▸ i.isLt
  let l:Z k:=⟨j,A⟩
  have m:b=cR n (Sm (SS k)) l∧f=(bL n (Sm (SS k))).drop (j+1):=by
   obtain⟨i,hi,bh,fh⟩:=h
   exact⟨(Ty hi:i=l) ▸ bh,fh⟩
  have⟨hb,hf⟩:=m
  have B:d.t^2<=w.length:=by rw [g,Sl,SF];omega
  let c:=iV d e (w.take (d.t^2)) f.flatten.length
  let p:=d0.eQ c b
  let u:=e++p
  have v:u.length+f.flatten.length<=n:=by
   simpa only [u,p,d0.eQ,Su,Th,To,SH] using s
  have z:(w.drop (d.t^2)).length=f.length*d.t^2:=by
   rw [List.length_drop,g,Sl,SF];omega
  have a:=N2 d l b f e w hb hf B s
  have r:=ih u (w.drop (d.t^2)) (l.val+1) hf v z
  have o:=a4 d a r
  have x:l.val+(b::f).length=l.val+1+f.length:=by simp;omega
  have q:e++e7.bA d.adj d.t e w (b::f)=
    u++e7.bA d.adj d.t u (w.drop (d.t^2)) f:=by
   change e++(p++_)=(_++_)++_
   rw [Sh]
   rfl
  rw [x,q]
  exact p8 d o (by simp only [Sl,SF];omega)
def qB (w:cF n k) (hw:d.c8=h7 w) (wl:w.length=k*d.t^2):
  let bs:=bL n (Sm (SS k))
  Run d (.aA .en) {} .ag (d5 (e7.bA d.adj d.t [] w bs) 0 0 [])
   (aT n k d.t):=by
 let bs:=bL n (Sm (SS k))
 have hl:bs.length=k:=f7.tq n _
 have hf:bs.flatten.length=n:=f7.xf n _
 have a:=wP d .en {} rfl rfl
 have b:=wP d .bL (gg d .en {}) rfl rfl
 have ao:=a4 d a b
 have sw:=vd d bs [] w 0 (by simp [bs]) (by simp [hf]) (by rwa [hl])
 simp only [hl,UA,Si] at sw
 rw [<-hw] at sw
 have KJ:=a4 d (a4 d ao sw) (b7 d _ k)
 have length:d.c8.length=k*d.t^2*(n+k):=by rw [hw];exact wl ▸ fp.Ci w
 simpa only [aT,source,length,a7.af,Sn] using KJ
def IX (b:0<n) (w:cF n k) (a:d.c8=h7 w) (c:w.length=k*d.t^2):
  Run d .aD {} .ag (d5 (e7.bA d.adj d.t [] w
   (bL n (Sm (SS k)))) 0 0 []) (1+aT n k d.t):=by
 have h:=xt d
 rw [if_neg (Nat.ne_of_gt b)] at h
 exact a4 d h (qB d w a c)
def qI{K L:Type}[DecidableEq K] (b:ah ↪ K) (a:aN->L)
  (M:L->a7.ay K L)
  (c:∀ l,l≠.ag->M (a l)=cm.bd b a (aj l))
  (g:0<n) (w:cF n k) (m:d.c8=h7 w) (f:w.length=k*d.t^2) (x y:K->cx)
  (h:∀ i,x (b i)=aa d {} i)
  (e:∀ i,y (b i)=aa d (d5 (e7.bA d.adj d.t [] w
   (bL n (Sm (SS k)))) 0 0 []) i)
  (o:∀ j,(∀ i,b i≠j)->y j=x j):
  Sa (Sc M) (cfg (a .aD) x) (Y (cfg (a .ag) y)) (1+aT n k d.t):=
 cm.run b a aj M .aD .ag rfl c false false _ _ x y h e o
  (IX d g w m f)
end zv
end
section
namespace gb
open Computability Turing
open a7 (aQ ay)
open bf (cfg)
open gY (cb)
open dw (bC bz cT aZ aE)
open e7 (cF)
open eh (mg)
private def bj{X:Type*}{f:X->Option X}{x y:X}{z:Option X}{a b:H}
  (h:Sa f x (Y y) a) (j:Sa f y z b):
  Sa f x z (a+b):=by
 simpa only [Sk b a] using Sp f a b x y z h j
variable{n k:H}[NeZero n] [NeZero k] (d:cb n k)
def iQ (n k t:H):=(1+gX.aT n k t)+e8.pY n k
lemma Nn{D:H}(a:List bC) (b:a.map bz=fp.es n k D):
  (eh.a6 (n:=n) (k:=k) a).length=D∧
   fp.dM (eh.a6 (n:=n) (k:=k) a)=a:=by
 obtain⟨w,hw,rfl⟩:=fp.P3 a b
 simp [eh.CI,hw]
def bn (b:List bC) (i:b.map bz=fp.es n k (k*d.t^2))
  (a:Option (qZ3 n)):
  let g:=eh.gd (k:=k) d.adj d.t (fy n k)
  Sa (Sc aj) (cfg aH (aa (eN d b) a {}))
   (Y (cfg (.bz .aF) (aa (eN d b) (g b a) {}))) (iQ n k d.t):=by
 let w:=eh.a6 (n:=n) (k:=k) b
 let aY:=eN d b
 let f:=e7.bA d.adj d.t [] w (fy n k)
 obtain⟨len,hpack⟩:=Nn b i
 have h:aY.c8=gY.h7 w:=congrArg aE hpack.symm
 let e:=aa aY a (gY.d5 f 0 0 [])
 have c:Sa (Sc aj) (cfg aH (aa aY a {}))
   (Y (cfg (.tail e8.aH) e)) (1+gX.aT n k d.t):=
  zv.qI aY SR th aj Er
   (Sm (SS n)) w h len _ _ (fun _=>rfl) (fun _=>rfl)
   (by intro j off;cases j with | inl q=>exact (off q rfl).elim | inr q=>rfl)
 exact bj c (Py aY w a)
lemma O2 (b:List bC) (f:aZ b=0):
  kP.result (eh.gd (k:=k) d.adj d.t (fy n k))
   (cT b) b none=Y (eh.pq (k:=k) d.adj d.t (fy n k) b):=by
 let c:=eh.gd (k:=k) d.adj d.t (fy n k)
 let P (s:Option (qZ3 n)):=∃ q,s=Y q
 have e ds a:P (c ds a):=by
  cases a<;>exact⟨_,rfl⟩
 have h:=fp.BG c P (fun ds a _=>e ds a)
  (cT b) b b (e b) none (fp.DE b b f rfl)
 obtain⟨r,hr⟩:=h
 change kP.result c _ _ none=Y ((kP.result c _ _ none).getD 1)
 rw [hr]
 rfl
def jb (n k t:H):=
 let D:=k*t^2
 let L:=D*(n+k)
 (n*k)^D*(iQ n k t+3*L+2)+(L+3)
def px (b:List bC) (i:aZ b=0)
  (m:b.map bz=fp.es n k (k*d.t^2)):
  let r:=eh.aO (k:=k) d.adj d.t (fy n k)
  Sa (Sc aj) (cfg aH (aa (eN d b) none {}))
   (Y (cfg .ag (pk d r))) (jb n k d.t):=by
 let D:=k*d.t^2
 have f:(fy n k).length=k:=f7.tq n _
 have z:b=mg (n:=n) (k:=k) D:=
  oK.q3 (m.trans (eh.vC D).symm)
   (i.trans (eh.vD D).symm)
 have o:(aE b).length=D*(n+k):=by
  rw [z,mg,fp.Ci,Sn]
 have h:cT b=(n*k)^D:=by
  rw [z,mg,fp.Mi,Sn]
 let e:=eh.gd (k:=k) d.adj d.t (fy n k)
 have c:=kP.xj aj uI yg M1
  (fun a=>aa d a {}) e (iQ n k d.t) b none
  (fun ds a g=>by
   rw [aq,aq]
   exact bn d ds (g.trans m) a) i
 rw [aq,aq] at c
 have l:=O2 d b i
 change kP.result e _ _ none=_ at l
 rw [l] at c
 have j:=bj c (clean d (eh.pq (k:=k) d.adj d.t (fy n k) b) b)
 rw [h,o] at j
 have g:eh.aO (k:=k) d.adj d.t (fy n k)=
   eh.pq (k:=k) d.adj d.t (fy n k) b:=by
  simp only [eh.aO,dif_neg (SS n),f]
  rw [z]
 dsimp only
 rw [g]
 exact j
def qI{K L:Type}[DecidableEq K] (b:ah ↪ K) (a:aN->L)
  (M:L->ay K L) (e:∀ q,q≠.ag->M (a q)=cm.bd b a (aj q))
  (c:List bC) (h:aZ c=0) (l:c.map bz=fp.es n k (k*d.t^2))
  (x y:qZ1 K)
  (m:∀ i,x (b i)=aa (eN d c) none {} i)
  (f:∀ i,y (b i)=pk d (eh.aO (k:=k) d.adj d.t (fy n k)) i)
  (g:∀ i,(∀ j,b j≠i)->y i=x i):
  Sa (Sc M) (cfg (a aH) x) (Y (cfg (a .ag) y)) (jb n k d.t):=
 cm.run b a aj M aH .ag rfl e false false _ _ x y m f g (px d c h l)
end gb
end
section
namespace gb
def DA{R:Type*}[CommSemiring R] (n k:R):=
 ((8*k+2)*n^3+7*n^2+8*n+3)+(13*n^4+4*n^3+5*n^2+6*n+3)+(1+(8*n^2+8))+(3*n^2+n*k+4)
noncomputable def xY (k t:H):qZ6:=
 let x:=TA
 let K:=SW k
 let D:=k*t^2
 let L:=SW D*(x+K)
 (x*K)^D*((1+gX.dt k t)+DA x K+3*L+2)+(L+3)
lemma HW (n k t:H):(xY k t).eval n=jb n k t:=by
 simp [xY,jb,iQ,gX.HX,DA,
  e8.pY,mm.bF,dF.dH]
end gb
end
section
namespace jA
open Turing Computability
open a7 (ay aQ af aL an)
open bf (cfg AddPorts c1)
open dw (bC a0 aE aZ bz)
open b3 (next)
abbrev ah:=Z 8
inductive ak where
 | ao | aA | aR | eS
 | bA (aP:Bool) (Do:kb.ak)
 | clean | ag
 deriving DecidableEq,Fintype
def bO (a:Bool):c1 ah where
 toAddPorts:=⟨0,1,2,by decide,by decide,by decide⟩
 ee:=if a then 4 else 3
 aU:=5
 l8:=by cases a<;>decide
 js:=by cases a<;>decide
 jm:=by cases a<;>decide
def cp:AddPorts ah:=⟨7,6,2,by decide,by decide,by decide⟩
def nA (a:Bool):kb.ak->ak
 | .ed=>if a then .bA false .eS else .eS
 | .pG=>.ag
 | s=>.bA a s
def aj:ak->ay ah ak
 | .ao=>.push 0 (fun _=>aL) (an .aA)
 | .aA=>bf.cJ cp .aA .aR
 | .aR=>cy.bB 2 7 .aR .eS
 | .eS=>d1.dA 6 (.bA true .eS) .clean
 | .bA aP s=>kb.ax (bO aP) (nA aP) s
 | .clean=>.pop 0 (fun _ _=>false) (an .ag)
 | .ag=>.halt
def aa (n k d b:H) (a:H0):qZ1 ah:=
 ![af 1,[],[],af n,af k,a,af b,af d]
def gZ (n k d:H) (a:H0):qZ1 ah:=
 ![[],[],[],af n,af k,a,[],af d]
def eZ (n k d:H):List bC:=
 (SK d [⟨0,n-1⟩,⟨0,k-1⟩]).flatten
private abbrev E (t:H) (p:ak) (x:qZ1 ah)
  (q:ak) (y:qZ1 ah):=
 (next (Sc aj))^[t] (Y (cfg p x))=Y (cfg q y)
private lemma a4{a b p q r x y z}(h:E a p x q y) (g:E b q y r z):
  E (a+b) p x r z:=by
 change (next (Sc aj))^[a+b] _=_
 rw [Sk a b,Sf,h,g]
private lemma aq (a:Bool) (n k d f:H) (w z:H0):
  (bO a).aq (aa n k d f w) (af 1) [] []
   (af (if a then k else n)) z=aa n k d f z:=by
 funext i
 cases a<;>fin_cases i<;>rfl
private lemma bA (a:Bool) (n k d f:H) (b:H0)
  (c:0 < if a then k else n):
  E (2*(if a then k else n)+8) (.bA a .eS) (aa n k d f b)
   (if a then .bA false .eS else .eS)
   (aa n k d f (a0 ⟨0,(if a then k else n)-1⟩++b)):=by
 have e:kb.cI aj (bO a) (nA a):=by
  intro q h h'
  cases q<;>first | rfl | contradiction
 have h:=kb.rx aj (bO a) (nA a) e
  (aa n k d f b) 1 (if a then k else n) b
 simpa [E,kb.ba,kb.rd,
  kb.result,kb.d8,
  kb.qc,c,ne_of_gt c,or_self,if_false,
  or_true,decide_true,if_true,List.replicate_one,List.flatten_singleton,
  aE,List.flatMap_cons,List.flatMap_nil,Sj,nA,aq,SH] using h
lemma bE (n k d f:H) (a:H0) (g:0<n) (e:0<k):
  E (f*(2*(n+k)+17)+1) .eS (aa n k d f a) .clean
   (aa n k d 0 (aE (eZ n k f)++a)):=by
 induction f generalizing a with
 | zero=>
  simp [E,aj,d1.dA,next,cfg,Sc,
   Sd,aa,af,an,eZ,aE]
 | succ f ih=>
  have first:E 1 .eS (aa n k d (f+1) a) (.bA true .eS) (aa n k d f a):=by
   simp [E,aj,d1.dA,next,cfg,Sc,
    Sd,aa,af,an,Sg]
   funext i;fin_cases i <;> rfl
  have b:=a4 (a4 first (bA true n k d f a e))
   (bA false n k d f (a0 ⟨0,k-1⟩++a) g)
  have c:=a4 b (ih _)
  simp only [SC,if_true,if_false] at c
  have h:1+(2*k+8)+(2*n+8)+(f*(2*(n+k)+17)+1)=(f+1)*(2*(n+k)+17)+1:=by ring
  rw [h] at c
  simpa [eZ,SE,aE,TY,List.flatten_append,Sh] using c
def bt (n k d:H):=d*(2*(n+k)+19)+5
lemma rx (n k d:H) (c:H0) (j:0<n) (g:0<k):
  E (bt n k d) .ao (gZ n k d c) .ag
   (gZ n k d (aE (eZ n k d)++c)):=by
 have l:E 1 .ao (gZ n k d c) .aA (aa n k d 0 c):=by
  simp [E,aj,next,cfg,Sc,Sd,gZ,aa,af,an]
  funext i;fin_cases i<;>rfl
 have f:E (2*d+2) .aA (aa n k d 0 c) .eS (aa n k d d c):=by
  have h:=bf.hY aj cp .aA .aR .eS rfl rfl (aa n k d 0 c) d
  have a:cp.aq (aa n k d 0 c) (af d) [] []=aa n k d 0 c:=by funext i;fin_cases i<;>rfl
  have b:cp.aq (aa n k d 0 c) (af d) (af d) []=aa n k d d c:=by funext i;fin_cases i<;>rfl
  rwa [a,b] at h
 have e (w):E 1 .clean (aa n k d 0 w) .ag (gZ n k d w):=by
  simp [E,aj,next,cfg,Sc,Sd,gZ,aa,af,an]
  funext i;fin_cases i<;>rfl
 have h:=a4 (a4 (a4 l f) (bE n k d d c j g)) (e _)
 convert h using 1<;>simp [bt]<;>ring
lemma vD (n k d:H):aZ (eZ n k d)=0:=by
 induction d with
 | zero=>rfl
 | succ d ih=>simp_all [eZ,Sg,aZ]
lemma vC (n k d:H) (b:0<n) (a:0<k):
  (eZ n k d).map bz=fp.es n k d:=by
 induction d with
 | zero=>rfl
 | succ d ih=>
  simp only [eZ,Sg,To,List.flatten_nil,
   TO,SG,Vk,bz,Si,
   UC b,UC a,fp.es] at ih ⊢
  exact congrArg (fun t=>n::k::t) ih
def aC:FinTM2 where
 K:=ah
 k₀:=7
 k₁:=5
 Γ _:=aQ
 Λ:=ak
 main:=.ao
 σ:=Bool
 initialState:=false
 m:=aj
def Ko (n k d:H) (a:H0) (b:0<n) (c:0<k):
  Sa aC.step (cfg ak.ao (gZ n k d a))
   (Y (cfg ak.ag (gZ n k d (aE (eZ n k d)++a)))) (bt n k d):=
 ⟨⟨_,rx n k d a b c⟩,le_rfl⟩
end jA
end
section
namespace lC
open Turing Computability
open a7 (aQ ay af)
open bf (cfg AddPorts c1 cJ ig)
open cy (bB)
open b3 (next)
abbrev ah:=Z 7
inductive ak where
 | aA | aR | bE (jh:Bool) | add (jh:Bool) | fC (jh:Bool)
 | aJ (jh:Bool) | clean | ag
 deriving DecidableEq,Fintype
def cp:AddPorts ah:=⟨0,2,5,by decide,by decide,by decide⟩
def mul (a:Bool):c1 ah where
 src:=if a then 1 else 0
 dst:=if a then 4 else 3
 tmp:=5
 ee:=if a then 3 else 2
 aU:=6
 sd:=by cases a<;>decide
 ts:=by cases a<;>decide
 td:=by cases a<;>decide
 l8:=by cases a<;>decide
 js:=by cases a<;>decide
 jm:=by cases a<;>decide
def cq:Bool->ak | false=>.bE true | true=>.clean
def aj:ak->ay ah ak
 | .aA=>cJ cp .aA .aR
 | .aR=>bB 5 0 .aR (.bE false)
 | .bE b=>ig (mul b) (.add b) (.aJ b)
 | .add b=>cJ (mul b).toAddPorts (.add b) (.fC b)
 | .fC b=>bB 5 (mul b).src (.fC b) (.bE b)
 | .aJ b=>bB 6 (mul b).ee (.aJ b) (cq b)
 | .clean=>a9.bR 2 .clean .ag
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=0
 k₁:=4
 Γ _:=aQ
 Λ:=ak
 main:=.aA
 σ:=Bool
 initialState:=false
 m:=aj
def aa (t k a b c:H):qZ1 ah:=
 ![af t,af k,af a,af b,af c,[],[]]
def bt (t k:H):=2*k*t^2+6*t^2+7*t+7
private abbrev E (T:H) (a:ak) (x:qZ1 ah) (b:ak) (y:qZ1 ah):=
 (next (Sc aj))^[T] (Y (cfg a x))=Y (cfg b y)
private lemma a4{s t a b c x y z}(h:E s a x b y) (g:E t b y c z):E (s+t) a x c z:=by
 change (next (Sc aj))^[s+t] _=_
 rw [Sk s t,Sf,h,g]
private lemma dG (b:Bool) (a n:H) (c:qZ1 ah):
  E (n*(2*a+4)+2) (.bE b) ((mul b).aq c (af a) (af 0) [] (af n) [])
   (cq b) ((mul b).aq c (af a) (af (n*a)) [] (af n) []):=by
 simpa only [E,Si] using bf.n1 aj (mul b) (.bE b) (.add b)
  (.fC b) (.aJ b) (cq b) rfl rfl rfl rfl c a n 0
lemma run (t k:H):E (bt t k) .aA (aa t k 0 0 0) .ag (aa t k 0 (t^2) (k*t^2)):=by
 have g (d):cp.aq (aa t k 0 0 0) (af t) (af d) []=aa t k d 0 0:=by
  funext i;fin_cases i<;>rfl
 have e (s):(mul false).aq (aa t k t 0 0) (af t) (af s) [] (af t) []=aa t k t s 0:=by
  funext i;fin_cases i<;>rfl
 have f (d):(mul true).aq (aa t k t (t^2) 0) (af k) (af d) [] (af (t^2)) []=aa t k t (t^2) d:=by
  funext i;fin_cases i<;>rfl
 have j:E (2*t+2) .aA (aa t k 0 0 0) (.bE false) (aa t k t 0 0):=by
  have h:=bf.hY aj cp .aA .aR (.bE false) rfl rfl (aa t k 0 0 0) t
  change E _ _ (cp.aq _ _ (af 0) []) _ _ at h
  rwa [g,g] at h
 have b:=dG false t t (aa t k t 0 0)
 change E _ _ ((mul false).aq _ _ (af 0) _ _ _) _ _ at b
 rw [e,e,<-pow_two] at b
 have c:=dG true k (t^2) (aa t k t (t^2) 0)
 change E _ _ ((mul true).aq _ _ (af 0) _ _ _) _ _ at c
 rw [f,f,Ue (t^2) k] at c
 have a:=a9.da aj 2 .clean .ag rfl (aa t k t (t^2) (k*t^2))
 have l:Sb (aa t k t (t^2) (k*t^2)) (2:Z 7) []=aa t k 0 (t^2) (k*t^2):=by
  funext i;fin_cases i<;>rfl
 rw [l,show (aa t k t (t^2) (k*t^2) 2).length=t by simp [aa,af]] at a
 have h:=a4 (a4 (a4 j b) c) a
 convert h using 1
 unfold bt
 ring
def Kk (t k:H):Sa aC.step (cfg .aA (aa t k 0 0 0))
  (Y (cfg .ag (aa t k 0 (t^2) (k*t^2)))) (bt t k):=
 ⟨⟨_,run t k⟩,le_rfl⟩
end lC
end
section
namespace fI
open Computability Turing
open a7 (ay aQ af)
open bf (cfg)
open gb (ah p g6 x6)
open dw (aE)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev vY:=lC.ak
abbrev v7:=jA.ak
abbrev vX:=gb.aN
abbrev gD:ah:=p .aD
abbrev kp:ah:=p .bm
abbrev iR:ah:=p .bZ
abbrev j2:ah:=p .b8
abbrev El:ah:=g6
abbrev wS:ah:=x6
abbrev yK:ah:=p .jq
abbrev uE:ah:=p .cY
abbrev GW:ah:=p .c8
def yH:Z 7 ↪ ah:=⟨![j2,iR,p .a,yK,uE,p .b,p .c],by decide⟩
def eZ:Z 8 ↪ ah:=⟨![p .a,p .b,p .c,gD,iR,GW,p .tmp,uE],by decide⟩
inductive ak where
 | ao | bD (s:vY) | zero (s:v7) | mx | dX (s:vX) | my | ag
 deriving DecidableEq,Fintype
def u6:vY->ak | .ag=>.zero .ao | q=>.bD q
def vB:v7->ak | .ag=>.mx | q=>.zero q
def uZ:vX->ak | .ag=>.my | q=>.dX q
abbrev aH:=ak.ao
def aj:ak->ay ah ak
 | .ao=>nk.vy gD .ag (.bD .aA)
 | .bD q=>cm.bd yH u6 (lC.aj q)
 | .zero q=>cm.bd eZ vB (jA.aj q)
 | .mx=>a9.bR uE .mx (.dX gb.aH)
 | .dX q=>cm.bd (SZ _) uZ (gb.aj q)
 | .my=>a9.bR yK .my .ag
 | .ag=>.halt
lemma OU (q:vY) (h:q≠.ag):aj (u6 q)=cm.bd yH u6 (lC.aj q):=by
 cases q<;>first | rfl | contradiction
lemma Qx (q:v7) (h:q≠.ag):aj (vB q)=cm.bd eZ vB (jA.aj q):=by
 cases q<;>first | rfl | contradiction
lemma Ov (q:vX) (h:q≠.ag):aj (uZ q)=cm.bd (SZ _) uZ (gb.aj q):=by
 cases q<;>first | rfl | contradiction
variable{n k:H}(adj:qZ2 n) (t:H)
def aa (k:H) (b d:H) (e a:H0) (c:H):qZ1 ah
 | .inl (.inl i)=>match i with
  | .aD=>af n | .bZ=>af k | .b8=>af t | .bm=>bX.aS adj
  | .jq=>af b | .cY=>af d | .c8=>e
  | _=>[]
 | .inl (.inr _)=>[]
 | .inr i=>![[],[],a,af c,[]] i
abbrev aY (k:H):=aa adj t k 0 0 [] [] 0
abbrev aO (k:H) (r:qZ3 n):=aa adj t k 0 0 [] (e8.du r) (cost adj r)
private abbrev E (p:ak) (b:qZ1 ah) (q:ak) (c:qZ1 ah) (T:H):=
 Sa (Sc aj) (cfg p b) (Y (cfg q c)) T
def xt (k:H):E .ao (aY adj t k) (if n=0 then .ag else .bD .aA) (aY adj t k) 1:=by
 exact⟨⟨1,nk.DH aj gD .ao .ag (.bD .aA) rfl n (aY adj t k) rfl⟩,le_rfl⟩
def Hl (k:H):E (.bD .aA) (aY adj t k) (.zero .ao)
  (aa adj t k (t^2) (k*t^2) [] [] 0) (lC.bt t k):=by
  apply cm.run yH u6 lC.aj aj .aA .ag rfl OU
    false false _ _ _ _ ?_ ?_ ?_ (lC.Kk t k)
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i off
    rcases i with (q|q)|q
    · cases q <;> first | rfl | exact (off 3 rfl).elim | exact (off 4 rfl).elim
    · rfl
    · rfl
abbrev yL (n k t:H):=jA.eZ n k (k*t^2)
def MN (a:0<k) (b:0<n):
  E (.zero .ao) (aa adj t k (t^2) (k*t^2) [] [] 0) .mx
   (aa adj t k (t^2) (k*t^2) (aE (yL n k t)) [] 0) (jA.bt n k (k*t^2)):=by
  have j := jA.Ko n k (k*t^2) [] b a
  simp only [Sj] at j
  apply cm.run eZ vB jA.aj aj .ao .ag rfl Qx
    false false _ _ _ _ ?_ ?_ ?_ j
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i off
    rcases i with (q|q)|q
    · cases q <;> first | rfl | exact (off 5 rfl).elim
    · rfl
    · rfl
def mx (k:H) (c:H0):
  E .mx (aa adj t k (t^2) (k*t^2) c [] 0) (.dX gb.aH)
   (aa adj t k (t^2) 0 c [] 0) (k*t^2+1):=by
 let a:=[(uE,ak.mx)]
 have b:a9.kL aj (.dX gb.aH) a:=by repeat' constructor
 have h:=a9.n6 aj _ a b (aa adj t k (t^2) (k*t^2) c [] 0)
 have d:a9.g0 a (aa adj t k (t^2) (k*t^2) c [] 0)=aa adj t k (t^2) 0 c [] 0:=by
  funext i;rw [a9.oW]
  rcases i with (q|q)|q
  · cases q<;>rfl
  · rfl
  · fin_cases q<;>rfl
 rw [d] at h
 refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩
 change (af (k*t^2)).length+1+0<=_
 simp [af]
def my (k:H) (r:qZ3 n):
  E .my (aa adj t k (t^2) 0 [] (e8.du r) (cost adj r)) .ag
   (aO adj t k r) (t^2+1):=by
 let a:=[(yK,ak.my)]
 have b:a9.kL aj ak.ag a:=by repeat' constructor
 have h:=a9.n6 aj .ag a b (aa adj t k (t^2) 0 [] (e8.du r) (cost adj r))
 have c:a9.g0 a (aa adj t k (t^2) 0 [] (e8.du r) (cost adj r))=aO adj t k r:=by
  funext i;rw [a9.oW]
  rcases i with (q|q)|q
  · cases q<;>rfl
  · rfl
  · fin_cases q<;>rfl
 rw [c] at h
 refine⟨⟨_,h⟩,(a9.nH _ _).trans ?_⟩
 change (af (t^2)).length+1+0<=_
 simp [af]
end fI
end
section
namespace fI
open Computability Turing
open a7 (ay aQ af)
open bf (cfg)
open dw (aE)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
abbrev ah:=gb.ah
variable{n k:H}(adj:qZ2 n) (t:H)
def dX [NeZero n] [NeZero k]:
  let r:=lD.md adj k t (Sm (SS k))
  Sa (Sc aj)
   (cfg (.dX gb.aH) (aa adj t k (t^2) 0 (aE (yL n k t)) [] 0))
   (Y (cfg .my (aa adj t k (t^2) 0 [] (e8.du r) (cost adj r))))
      (gb.jb n k t) := by
  let d : gY.cb n k := ⟨adj,t,[],[],[]⟩
  have a := Sm (SS n)
  have b := Sm (SS k)
  apply gb.qI d (SZ _) uZ aj Ov
    (yL n k t) (jA.vD _ _ _) (jA.vC _ _ _ a b)
  · intro i; rcases i with (q|q)|q
    · cases q <;> rfl
    · rfl
    · fin_cases q <;> rfl
  · intro i; rcases i with (q|q)|q
    · cases q <;> rfl
    · rfl
    · fin_cases q <;> rfl
  · intro i h; exact (h i rfl).elim
def bt (n k t:H):=1+lC.bt t k+
 jA.bt n k (k*t^2)+(k*t^2+1)+gb.jb n k t+(t^2+1)
private def seq{p q r:ak}{b c e:qZ1 ah}{T U:H}
  (h:Sa (Sc aj) (cfg p b) (Y (cfg q c)) T)
  (j:Sa (Sc aj) (cfg q c) (Y (cfg r e)) U):
  Sa (Sc aj) (cfg p b) (Y (cfg r e)) (T+U):=by
 simpa only [Sk U T] using Sp _ T U _ _ _ h j
def px (b : 0<k) :
    let r := lD.md adj k t b
    Sa (Sc aj) (cfg aH (aY adj t k))
      (Y (cfg .ag (aO adj t k r))) (bt n k t) := by
  let _ : NeZero k := ⟨b.ne'⟩
  let r := lD.md adj k t b
  have a := xt adj t k
  by_cases c : n=0
  · subst n
    rw [if_pos rfl] at a
    obtain ⟨gk,rm⟩ := nk.HI adj r
    change cost adj r=0 at rm
    have d : aO adj t k r = aY adj t k := by
      change aa _ _ _ _ _ _ (bJ.al (ch.aB r)) (cost adj r) = _
      rw [gk,rm]
    dsimp only
    rw [d]
    exact {a with steps_le_m:=a.steps_le_m.trans (by unfold bt; omega)}
  · let _ : NeZero n := ⟨c⟩
    rw [if_neg c] at a
    exact seq (seq (seq (seq (seq a (Hl adj t k)) (MN adj t b (Sm c)))
      (mx adj t k _)) (dX (k:=k) adj t)) (my adj t k r)
noncomputable def dt (k t:H):qZ6:=
 let D:=SW (k*t^2)
 1+SW (lC.bt t k)+
  (D*(2*(TA+SW k)+19)+5)+(D+1)+gb.xY k t+
  SW (t^2+1)
lemma k4 (n k t:H):(dt k t).eval n=bt n k t:=by
 simp [dt,bt,jA.bt,gb.HW]
end fI
end
section
namespace j9
open Turing Computability
open a7 (ay aQ af)
open bf (cfg AddPorts cJ)
open cy (bB)
open e5 (bj b9)
open bX (aS)
open b5 (bb)
abbrev ah:=b5.ah 4
abbrev j6:=b5.ak
inductive aN where
 | kB | na | kZ | mC
 deriving DecidableEq
instance:Fintype aN where
 elems:={.kB,.na,.kZ,.mC}
 complete s:=by cases s<;>simp
def source:aN->ah
 | .kB | .kZ=>.inr 0
 | .na=>.inr 2
 | .mC=>.inr 3
def a8:aN->ah
 | .kB | .na=>.inl .row
 | .kZ | .mC=>.inl .cz
def aM (s:aN):AddPorts ah:=
 ⟨source s,a8 s,.inl .cV,by cases s<;>decide,by cases s<;>decide,by cases s<;>decide⟩
inductive gG where
 | add (s:aN) | aR (s:aN) | cD (l:j6) | dx | fv
 deriving DecidableEq
instance:Fintype gG where
 elems:=Finset.univ.image gG.add∪Finset.univ.image gG.aR∪
  Finset.univ.image gG.cD∪{.dx,.fv}
 complete p:=by cases p<;>simp [Finset.mem_image]
def cq : aN -> gG
 | .kB=>.add .na
 | .na=>.add .kZ
 | .kZ=>.add .mC
 | .mC=>.cD .aA
def iz (a:gG->Λ):j6->Λ
 | .ag=>a .dx
 | l=>a (.cD l)
def r4 (a:gG->Λ) (b:Λ):gG->ay ah Λ
 | .add s=>cJ (aM s) (a (.add s)) (a (.aR s))
 | .aR s=>bB (.inl .cV) (source s) (a (.aR s)) (a (cq s))
 | .cD l=>bW.bd (Sq ah) (iz a) (b5.aj 4 l)
 | .dx=>a9.bR (.inl .row) (a .dx) (a .fv)
 | .fv=>a9.bR (.inl .cz) (a .fv) b
def aa (n a m:H) (c:H0) (u v b d:H) (e:H0):qZ1 ah:=
 b5.aa n b d 0 c e ![af a,af m,af u,af v]
private def k1 (s:aN) (a u v:H):=
 match s with
 | .kB | .kZ=>a
 | .na=>u
 | .mC=>v
def n3{X:Type}(s:aN) (f:H->H->X) (q a:H):X:=
 match s with
 | .kB | .na=>f q a
 | .kZ | .mC=>f a q
def oP (s:aN) (n a m:H) (b:H0) (u v q d:H) (c:H0):=
 n3 s (fun i j=>aa n a m b u v i j c) q d
lemma D5 (s:aN) (n a m:H) (b:H0) (u v q d:H) (c:H0):
  (aM s).aq (oP s n a m b u v 0 d c) (af (k1 s a u v)) (af q) []=
   oP s n a m b u v q d c:=by
 funext j
 cases s<;>cases j with
 | inl k=>cases k<;>rfl
 | inr k=>fin_cases k<;>rfl
def lf{n a m:H}(b:a+m<=n) (u:Z m):Z n:=⟨a+u.val,by omega⟩
def ji (n:H):=5*n^2+10*n+10
lemma Mz (n a u v:H) (b:a+u<n) (c:a+v<n):
  (((2*a+2)+(2*u+2))+((2*a+2)+(2*v+2))+(5*n^2+4*n))+((a+u+1)+(a+v+1))<=ji n:=by
 unfold ji
 omega
section ir
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:gG->Λ) (ag:Λ)
 (ok:∀ l,M (ab l)=r4 ab ag l)
include ok in
def s7 (s:aN) (n a m:H) (c:H0) (u v q e:H) (d:H0):
  let b:=fun dst=>oP s n a m c u v dst e d
  Sa (Sc M) (cfg (ab (.add s)) (b q))
   (Y (cfg (ab (cq s)) (b (q+k1 s a u v)))) (2*k1 s a u v+2):=by
 have h:=bf.v8 M (aM s) (ab (.add s)) (ab (.aR s)) (ab (cq s))
  (ok (.add s)) (ok (.aR s)) (oP s n a m c u v 0 e d) (k1 s a u v) q
 simpa only [D5] using h
include ok in
def N7 (n a m:H) (e:H0) (u v:H) (d:H0):
  let b:=fun r c=>aa n a m e u v r c d
  Sa (Sc M) (cfg (ab (.add .kB)) (b 0 0))
   (Y (cfg (ab (.add .kZ)) (b (a+u) 0))) ((2*a+2)+(2*u+2)):=by
 have h:=s7 M ab ag ok .kB n a m e u v 0 0 d
 have t:=s7 M ab ag ok .na n a m e u v a 0 d
 simp only [oP,n3,k1,cq,Si] at h t
 exact bj h t
include ok in
def Gb (n a m:H) (e:H0) (u v r:H) (d:H0):
  let b:=fun c=>aa n a m e u v r c d
  Sa (Sc M) (cfg (ab (.add .kZ)) (b 0))
   (Y (cfg (ab (.cD .aA)) (b (a+v)))) ((2*a+2)+(2*v+2)):=by
 have h:=s7 M ab ag ok .kZ n a m e u v 0 r d
 have t:=s7 M ab ag ok .mC n a m e u v a r d
 simp only [oP,n3,k1,cq,Si] at h t
 exact bj h t
include ok in
private def v9{n:H}(d:qZ2 n) (a m u v:H) (r c:Z n) (e:H0):
  let b:=fun acc=>aa n a m (aS d) u v r c acc
  Sa (Sc M) (cfg (ab (.cD .aA)) (b e))
   (Y (cfg (ab .dx) (b (.bit (d r c)::e)))) (5*n^2+4*n):=by
 have f (l:j6) (hl:l≠.ag):M (iz ab l)=
   bW.bd (Sq ah) (iz ab) (b5.aj 4 l):=by
  cases l<;>first | exact ok _ | contradiction
 exact bW.eY (Sq ah) (iz ab)
  (b5.aj 4) M .ag rfl f _ _ rfl
  (b5.kU d r c e ![af a,af m,af u,af v])
private lemma wJ (n a m:H) (b:H0) (u v r c:H) (d:H0):
  Sb (aa n a m b u v r c d) (.inl .row) []=aa n a m b u v 0 c d:=by
 funext j;cases j with
 | inl k=>cases k<;>rfl
 | inr k=>rfl
private lemma wH (n a m:H) (b:H0) (u v r c:H) (d:H0):
  Sb (aa n a m b u v r c d) (.inl .cz) []=aa n a m b u v r 0 d:=by
 funext j;cases j with
 | inl k=>cases k<;>rfl
 | inr k=>rfl
include ok in
def F2 (n a m:H) (d:H0) (u v r c:H) (e:H0):
  let b:=fun i j=>aa n a m d u v i j e
  Sa (Sc M) (cfg (ab .dx) (b r c))
   (Y (cfg ag (b 0 0))) ((r+1)+(c+1)):=by
 let b:=fun i j=>aa n a m d u v i j e
 have f:=a9.da M (.inl .row) (ab .dx) (ab .fv) (ok .dx) (b r c)
 change (b3.next (Sc M))^[(af r).length+1] (Y (cfg (ab .dx) (b r c)))=
  Y (cfg (ab .fv) (Sb (b r c) (.inl .row) [])) at f
 rw [show Sb (b r c) (.inl .row) []=b 0 c from wJ n a m d u v r c e,
   show (af r).length=r by simp [af]] at f
 let first:Sa (Sc M) (cfg (ab .dx) (b r c))
   (Y (cfg (ab .fv) (b 0 c))) (r+1):=⟨⟨_,f⟩,le_rfl⟩
 have g:=a9.da M (.inl .cz) (ab .fv) ag (ok .fv) (b 0 c)
 change (b3.next (Sc M))^[(af c).length+1] (Y (cfg (ab .fv) (b 0 c)))=
  Y (cfg ag (Sb (b 0 c) (.inl .cz) [])) at g
 rw [show Sb (b 0 c) (.inl .cz) []=b 0 0 from wH n a m d u v 0 c e,
   show (af c).length=c by simp [af]] at g
 let h:Sa (Sc M) (cfg (ab .fv) (b 0 c))
   (Y (cfg ag (b 0 0))) (c+1):=⟨⟨_,g⟩,le_rfl⟩
 exact bj first h
include ok in
def yd{n:H}(e:qZ2 n) (a m:H) (k:a+m<=n) (u v:Z m) (d:H0):
  let b:=fun acc=>aa n a m (aS e) u v 0 0 acc
  Sa (Sc M) (cfg (ab (.add .kB)) (b d))
   (Y (cfg ag (b (.bit (cS.dN e a m k u v)::d)))) (ji n):=by
 let g:=aS e
 let r:=lf k u
 let c:=lf k v
 let w:=.bit (e r c)::d
 have h:=N7 M ab ag ok n a m g u v d
 have i:=Gb M ab ag ok n a m g u v (a+u.val) d
 have j:=v9 M ab ag ok e a m u v r c d
 have f:=F2 M ab ag ok n a m g u v r c w
 exact b9 (bj (bj (bj h i) j) f) (Mz n a u v r.isLt c.isLt)
end ir
end j9
end
section
namespace j9
open Turing Computability
open a7 (ay aQ af)
open bf (cfg AddPorts cJ)
open cy (bB)
open e5 (bj b9)
open d1 (dA)
open bX (aS)
inductive ak where
 | aA (cz:Bool) | aR (cz:Bool) | bE (cz:Bool) | eF (l:gG) | ag
 deriving DecidableEq
instance:Fintype ak where
 elems:=Finset.univ.image ak.aA∪Finset.univ.image ak.aR∪
  Finset.univ.image ak.bE∪Finset.univ.image ak.eF∪{.ag}
 complete l:=by cases l<;>simp [Finset.mem_image]
def c8 (a:Bool):ah:=if a then .inr 3 else .inr 2
def rK (a:Bool):AddPorts ah:=
 ⟨.inr 1,c8 a,.inl .cV,by cases a<;>decide,by decide,by cases a<;>decide⟩
def jX (a:Bool):ak:=if a then .eF (.add .kB) else .aA true
def zero (a:Bool):ak:=if a then .bE false else .ag
def ax (a:ak->Λ):ak->ay ah Λ
 | .aA s=>cJ (rK s) (a (.aA s)) (a (.aR s))
 | .aR s=>bB (.inl .cV) (.inr 1) (a (.aR s)) (a (.bE s))
 | .bE s=>dA (c8 s) (a (jX s)) (a (zero s))
 | .eF l=>r4 (fun q=>a (.eF q)) (a (.bE true)) l
 | .ag=>.halt
def cI (M:Λ->ay ah Λ) (a:ak->Λ):=
 ∀ l,l≠.ag->M (a l)=ax a l
structure oO (m:H) where
 bD:H
 ao:H
 adj:qZ2 bD
 AZ:ao+m<=bD
def oO.eM (w:oO m):qZ2 m:=
 cS.dN w.adj w.ao m w.AZ
def oO.gZ (w:oO m) (u v:H) (a:H0):=
 aa w.bD w.ao m (aS w.adj) u v 0 0 a
def rz (n a:H):=a*(1+ji n)+1
def iG (n m:H):=(2*m+2)+rz n m
def rV (n m a:H):=a*(1+iG n m)+1
def dH (n m:H):=(2*m+2)+rV n m m
section Full
variable{Λ:Type}(M:Λ->ay ah Λ) (ab:ak->Λ) (ok:cI M ab)
 {m:H}(w:oO m)
private def wZ:qt.vM ah Λ m where
 l2:=M
 aA s:=ab (.aA s)
 aR s:=ab (.aR s)
 bE s:=ab (.bE s)
 eF:=ab (.eF (.add .kB))
 ag:=ab .ag
 aM:=rK
 aa:=w.gZ
 cp s:=ok (.aA s) (by simp)
 bk s:=ok (.aR s) (by simp)
 aK s:=by cases s<;>exact ok _ (by simp)
 nJ s q j out:=by cases s<;>constructor<;>funext i<;>fin_cases i<;>rfl
include ok in
def x3 (a:H0):
  let b:=fun acc=>w.gZ 0 0 acc
  Sa (Sc M) (cfg (ab (.aA false)) (b a))
   (Y (cfg (ab .ag) (b (aS w.eM++a)))) (dH w.bD m):=by
 exact qt.bm (wZ M ab ok w) (ji w.bD) w.eM
  (yd M (fun l=>ab (.eF l)) (ab (.bE true)) (fun l=>ok (.eF l) (by simp)) w.adj w.ao m w.AZ) a
end Full
lemma wv (n m:H):dH n m=m^2*(5*n^2+10*n+13)+6*m+3:=by
 unfold dH rV iG rz ji
 ring
lemma wx{n m N:H}(d:m<=n) (c:n^2<=N):dH n m<=37*(N+1)^2:=by
 have b:n<=N+1:=by nlinarith
 have a:m^2<=N:=(TE d 2).trans c
 have e:m^2*n^2<=(N+1)^2:=by
  rw [pow_two (N+1)]
  exact UX (by omega) (by omega)
 have f:m^2*n<=(N+1)^2:=by
  rw [pow_two (N+1)]
  exact UX (by omega) b
 have g:N+1<=(N+1)^2:=by nlinarith
 rw [wv,show m^2*(5*n^2+10*n+13)=5*(m^2*n^2)+10*(m^2*n)+13*m^2 by ring]
 omega
def aC:FinTM2 where
 K:=ah
 k₀:=.inl .bm
 k₁:=.inl .aO
 Γ _:=aQ
 Λ:=ak
 main:=.aA false
 σ:=Bool
 initialState:=false
 m:=ax id
def xZ{n:H}(b:qZ2 n) (a m:H) (d:a+m<=n) (c:H0):
  Sa aC.step
   (cfg (ak.aA false) (aa n a m (aS b) 0 0 0 0 c))
   (Y (cfg ak.ag (aa n a m (aS b) 0 0 0 0
    (aS (cS.dN b a m d)++c)))) (dH n m):=
 x3 (ax id) id (fun _ _=>rfl) (⟨n,a,b,d⟩:oO m) c
end j9
end
section
namespace jz
open Turing Computability
open a7 (aQ ay af an)
open bf (AddPorts cfg)
open bJ (al a0)
open b3 (next)
inductive bb where | aD | c8 | tmp | aO
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aD,.c8,.tmp,.aO}
 complete:=by intro x;cases x<;>simp
inductive ak where | gK | qF | bE | fZ | nE | qE | ag
 deriving DecidableEq
instance:Fintype ak where
 elems:={.gK,.qF,.bE,.fZ,.nE,.qE,.ag}
 complete:=by intro x;cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
def ng (m:H):AddPorts (ah m) where
 src:=.inl .aD
 dst:=.inl .c8
 tmp:=.inl .tmp
 sd:=by simp
 ts:=by simp
 td:=by simp
def vn (m:H):AddPorts (ah m) where
 src:=.inl .c8
 dst:=.inl .aO
 tmp:=.inl .tmp
 sd:=by simp
 ts:=by simp
 td:=by simp
def ax{L:Type}(m:H) (a:ak->L):ak->ay (ah m) L
 | .gK=>ck.dB (ng m) (a .gK) (a .qF)
 | .qF=>ck.dW (ng m) (a .qF) (a .bE)
 | .bE=>d1.dA (.inl .c8) (a .fZ) (a .ag)
 | .fZ=>.push (.inl .aO) (fun _=>.comma) (an (a .nE))
 | .nE=>ck.dB (vn m) (a .nE) (a .qE)
 | .qE=>ck.dW (vn m) (a .qE) (a .bE)
 | .ag=>.halt
def cI{m:H}{L:Type}(M:L->ay (ah m) L) (a:ak->L):=
 ∀ l,l≠.ag->M (a l)=ax m a l
def aa{m:H}(b e a c:H0) (d:qZ1 (Z m)):qZ1 (ah m)
 | .inl .aD=>b | .inl .c8=>e | .inl .tmp=>a
 | .inl .aO=>c | .inr i=>d i
lemma Qo{m}(w c a:H0) (b:qZ1 (Z m)):
  (ng m).aq (aa w [] [] a b) w c []=aa w c [] a b:=by
 funext k;rcases k with s | i
 · cases s<;>rfl
 · rfl
lemma Qe{m}(w c a out':H0) (b:qZ1 (Z m)):
  (vn m).aq (aa w c [] a b) c out' []=aa w c [] out' b:=by
 funext k;rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma OG{m}(w c tmp out z:H0) (ai:qZ1 (Z m)):
  Sb (aa w c tmp out ai) (.inl .c8) z=aa w z tmp out ai:=by
 funext k;rcases k with s | i
 · cases s<;>rfl
 · rfl
@[simp] private lemma u0{m}(w c tmp out z:H0) (ai:qZ1 (Z m)):
  Sb (aa w c tmp out ai) (.inl .aO) z=aa w c tmp z ai:=by
 funext k;rcases k with s | i
 · cases s<;>rfl
 · rfl
private lemma a4{X:Type*}{f:X->X}{a b c:X}{i j:H}
  (h:f^[i] a=b) (k:f^[j] b=c):f^[i+j] a=c:=by
 rw [Sk i j,Sf,h,k]
variable{m:H}{L:Type}(M:L->ay (ah m) L) (ab:ak->L)
 (ok:cI M ab) (ai:qZ1 (Z m))
include ok in
lemma wQ (n:H) (a:H0):
  (next (Sc M))^[2*n+2] (Y (cfg (ab .gK) (aa (af n) [] [] a ai)))=
   Y (cfg (ab .bE) (aa (af n) (af n) [] a ai)):=by
 have h:=ck.eI M (ng m) (ab .gK) (ab .qF)
  (ab .bE) (ok _ (by simp)) (ok _ (by simp)) (aa (af n) [] [] a ai) (af n) []
 simpa only [Qo,Sj,af,Sn] using h
include ok in
lemma GG (w:H0) (c:H) (a:H0):
  (next (Sc M))^[2*c+2] (Y (cfg (ab .nE) (aa w (af c) [] a ai)))=
   Y (cfg (ab .bE) (aa w (af c) [] (af c++a) ai)):=by
 have h:=ck.eI M (vn m) (ab .nE) (ab .qE)
  (ab .bE) (ok _ (by simp)) (ok _ (by simp)) (aa w (af c) [] a ai) (af c) a
 simpa only [Qe,af,Sn] using h
include ok in
private lemma ma (w:H0) (c:H) (a:H0):
  (next (Sc M))^[1] (Y (cfg (ab .bE) (aa w (af (c+1)) [] a ai)))=
   Y (cfg (ab .fZ) (aa w (af c) [] a ai)):=by
 simp [next,cfg,Sc,ok .bE (by decide),ax,d1.dA,
  Sd,an,af,Sg,aa,OG]
include ok in
lemma fZ (w:H0) (c:H) (a:H0):
  (next (Sc M))^[1] (Y (cfg (ab .fZ) (aa w (af c) [] a ai)))=
   Y (cfg (ab .nE) (aa w (af c) [] (.comma::a) ai)):=by
 simp [next,cfg,Sc,ok .fZ (by decide),ax,Sd,an,aa,u0]
include ok in
lemma rL (w:H0) (c:H) (a:H0):
  (next (Sc M))^[c^2+3*c+1] (Y (cfg (ab .bE) (aa w (af c) [] a ai)))=
   Y (cfg (ab .ag) (aa w [] [] (al (Sx c)++a) ai)):=by
 induction c generalizing a with
 | zero=>simp [next,cfg,Sc,ok .bE (by decide),ax,d1.dA,
   Sd,an,af,aa,al]
 | succ c ih=>
  have h₁:=ma M ab ok ai w c a
  have h₂:=fZ M ab ok ai w c a
  have h₃:=GG M ab ok ai w c (.comma::a)
  have h:=a4 (a4 (a4 h₁ h₂) h₃) (ih (af c++.comma::a))
  have b:1+1+(2*c+2)+(c^2+3*c+1)=(c+1)^2+3*(c+1)+1:=by ring
  rw [b] at h
  simpa only [Tj,bJ.oa,
   bJ.jk,bJ.Nv,
   a0,Sh,Sj,SV] using h
def ba (n:H):=n^2+5*n+3
include ok in
lemma M4 (n:H) (a:H0):
  (next (Sc M))^[ba n] (Y (cfg (ab .gK) (aa (af n) [] [] a ai)))=
   Y (cfg (ab .ag) (aa (af n) [] [] (al (Sx n)++a) ai)):=by
 have h:=a4 (wQ M ab ok ai n a) (rL M ab ok ai (af n) n a)
 have b:2*n+2+(n^2+3*n+1)=ba n:=by unfold ba;ring
 rw [b] at h
 exact h
abbrev aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .aD
 k₁:=.inl .aO
 Γ _:=aQ
 Λ:=ak
 main:=.gK
 σ:=Bool
 initialState:=false
 m:=ax m id
def M5 (n:H) (a:H0) (b:qZ1 (Z m)):
  Sa (aC m).step
   (cfg ak.gK (aa (af n) [] [] a b))
   (Y (cfg ak.ag (aa (af n) [] [] (al (Sx n)++a) b))) (ba n):=
 ⟨⟨_,M4 (ax m id) id (fun _ _=>rfl) b n a⟩,le_rfl⟩
lemma HK (n:H):ch.aB (Sq (Z n))=Sx n:=by
 apply Tm (by simp [ch.aB])
 simp [ch.aB]
def xN (n:H) (a:H0) (b:qZ1 (Z m)):
  Sa (aC m).step
   (cfg ak.gK (aa (af n) [] [] a b))
   (Y (cfg ak.ag (aa (af n) [] []
    (al (ch.aB (Sq (Z n)))++a) b))) (ba n):=by
 rw [HK]
 exact M5 n a b
end jz
end
section
namespace nj
open Computability Turing
open a7 (aQ ay an aL af)
open bf (AddPorts cfg)
open ck (c6 dB dW eI)
open b3 (next)
open bJ (al a0)
open cS (a3 gm)
open ch (aB)
inductive bb where | left | right | lf | out | rev | tmp deriving DecidableEq
instance:Fintype bb where
 elems:={.left,.right,.lf,.out,.rev,.tmp}
 complete x:=by cases x<;>simp
inductive aN where | reverse | bA | fE | sH | left | rH | ag deriving DecidableEq
instance:Fintype aN where
 elems:={.reverse,.bA,.fE,.sH,.left,.rH,.ag}
 complete x:=by cases x<;>simp
abbrev ah (m:H):=bb⊕Z m
def bY (m:H) (a:Bool):AddPorts (ah m) where
 src:=.inl (if a then .lf else .left)
 dst:=.inl .out
 tmp:=.inl .tmp
 sd:=by cases a<;>simp
 ts:=by cases a<;>simp
 td:=by simp
def kz (z:aQ):aN:=if z=.comma then .fE else .bA
def aj (m:H):aN->ay (ah m) aN
 | .reverse=>c6 (.inl .right) (an .bA) fun z=>.push (.inl .rev) (fun _=>z) (an .reverse)
 | .bA=>c6 (.inl .rev) (an .left) fun z=>
  .push (.inl .right) (fun _=>z) (.push (.inl .out) (fun _=>z) (an (kz z)))
 | .fE=>dB (bY m true) .fE .sH
 | .sH=>dW (bY m true) .sH .bA
 | .left=>dB (bY m false) .left .rH
 | .rH=>dW (bY m false) .rH .ag
 | .ag=>.halt
def aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .right
 k₁:=.inl .out
 Γ _:=aQ
 Λ:=aN
 main:=.reverse
 σ:=Bool
 initialState:=false
 m:=aj m
def aa{m:H}(l r s o v t:H0) (a:qZ1 (Z m)):qZ1 (ah m)
 | .inl .left=>l | .inl .right=>r | .inl .lf=>s
 | .inl .out=>o | .inl .rev=>v | .inl .tmp=>t | .inr i=>a i
@[simp] private lemma QQ{m}(l r s o v t) (base:qZ1 (Z m)):aa l r s o v t base (.inl .right)=r:=rfl
@[simp] private lemma u1{m}(l r s o v t) (base:qZ1 (Z m)) (z:H0):
  Sb (aa l r s o v t base) (.inl .right) z=aa l z s o v t base:=by
 funext p
 rcases p with p | p
 · cases p<;>rfl
 · rfl
@[simp] private lemma IH{m}(l r s o v t) (base:qZ1 (Z m)):aa l r s o v t base (.inl .out)=o:=rfl
@[simp] private lemma Di{m}(l r s o v t) (base:qZ1 (Z m)) (z:H0):
  Sb (aa l r s o v t base) (.inl .out) z=aa l r s z v t base:=by
 funext p
 rcases p with p | p
 · cases p<;>rfl
 · rfl
@[simp] private lemma xm{m}(l r s o v t) (base:qZ1 (Z m)):aa l r s o v t base (.inl .rev)=v:=rfl
@[simp] private lemma yF{m}(l r s o v t) (base:qZ1 (Z m)) (z:H0):
  Sb (aa l r s o v t base) (.inl .rev) z=aa l r s o z t base:=by
 funext p
 rcases p with p | p
 · cases p<;>rfl
 · rfl
private abbrev q{m}(b:aN) (l r s o v t:H0) (a:qZ1 (Z m)):=
 Y (cfg b (aa l r s o v t a))
private lemma seq{X:Type*}{f:X->X}{a b c:X}{i j:H}
  (h:f^[i] a=b) (k:f^[j] b=c):f^[i+j] a=c:=by
 rw [Sk i j,Sf,h,k]
lemma NV{m}(z:aQ) (l r s o v:H0) (a:qZ1 (Z m)):
  next (Sc (aj m)) (q .reverse l (z::r) s o v [] a)=q .reverse l r s o (z::v) [] a:=by
 cases z with
 | bit b=>cases b<;>simp [q,next,cfg,Sc,aj,Sd,c6,an]
 | _=>simp [q,next,cfg,Sc,aj,Sd,c6,an]
lemma NS{m}(l r s o v:H0) (a:qZ1 (Z m)):
  (next (Sc (aj m)))^[r.length+1] (q .reverse l r s o v [] a)=
   q .bA l [] s o (r.reverse++v) [] a:=by
 induction r generalizing v with
 | nil=>simp [q,next,cfg,Sc,aj,Sd,c6,an]
 | cons z zs ih=>
  rw [Sl,Se,NV,ih]
  simp
lemma AI{m}(z:aQ) (l r s o v:H0) (a:qZ1 (Z m)):
  next (Sc (aj m)) (q .bA l r s o (z::v) [] a)=
   q (kz z) l (z::r) s (z::o) v [] a:=by
 cases z with
 | bit b=>cases b<;>simp [q,next,cfg,Sc,aj,Sd,c6,an]
 | _=>simp [q,next,cfg,Sc,aj,Sd,c6,an]
lemma LV{m}(l r s o v t c b:H0) (a:qZ1 (Z m)):
  (bY m true).aq (aa l r c b v [] a) s o t=aa l r s o v t a:=by
 funext p
 rcases p with p | p
 · cases p<;>rfl
 · rfl
lemma KZ{m}(l r s o t c b:H0) (a:qZ1 (Z m)):
  (bY m false).aq (aa c r s b [] [] a) l o t=aa l r s o [] t a:=by
 funext p
 rcases p with p | p
 · cases p<;>rfl
 · rfl
lemma GC{m}(l r s o v:H0) (a:qZ1 (Z m)):
  (next (Sc (aj m)))^[2*s.length+2] (q .fE l r s o v [] a)=
   q .bA l r s (s++o) v [] a:=by
 have h:=eI (aj m) (bY m true) .fE .sH .bA rfl rfl
  (aa l r s o v [] a) s o
 simpa only [LV] using h
def gx (k:H) (z:aQ):=if z=.comma then af k++[.comma] else [z]
private def ai (k:H) (z:aQ):=if z=.comma then 2*k+2 else 0
private lemma y3{m}(k:H) (z:aQ) (l r o v:H0) (a:qZ1 (Z m)):
  (next (Sc (aj m)))^[1+ai k z] (q .bA l r (af k) o (z::v) [] a)=
   q .bA l (z::r) (af k) (gx k z++o) v [] a:=by
  by_cases b : z = .comma
  · subst z
    rw [show 1+ai k .comma = (2*k+2)+1 by simp [ai]; omega, Se, AI]
    simpa [gx, af, kz, Sh] using GC l (.comma::r) (af k) (.comma::o) v a
  · simpa [ai, gx, kz, b] using AI z l r (af k) o v a
def mL (k:H) (w:H0):=w.length+(2*k+2)*w.count .comma+1
lemma HA{m}(k:H) (l v r o:H0) (a:qZ1 (Z m)):
  (next (Sc (aj m)))^[mL k v] (q .bA l r (af k) o v [] a)=
   q .left l (v.reverse++r) (af k) (v.reverse.flatMap (gx k)++o) [] [] a:=by
 induction v generalizing r o with
 | nil=>simp [mL,q,next,cfg,Sc,aj,Sd,c6,an]
 | cons z zs ih=>
  have b:mL k (z::zs)=(1+ai k z)+mL k zs:=by
   by_cases c:z=.comma
   · subst z;simp [mL,ai,Nat.mul_add];omega
   · simp [mL,ai,c];omega
  rw [b]
  simpa only [Ul,TY,List.flatMap_singleton,Sh,
   SV] using seq (y3 k z l r o zs a) (ih (z::r) (gx k z++o))
lemma H4 (k x:H):(a0 x).flatMap (gx k)=a0 (k+x):=by
 induction x with
 | zero=>simp [a0,af,gx]
 | succ x ih=>
  simp only [a0,af,Nat.add_succ,Sg,TZ,
   List.flatMap_cons] at ih ⊢
  simp only [gx,aL,reduceCtorEq,if_false,SV]
  exact congrArg (aL::·) ih
lemma H5 (k:H) (a:qZ5):
  (al a).flatMap (gx k)=al (a.map (k+·)):=by
 induction a with
 | nil=>rfl
 | cons x a ih=>simp only [bJ.jk,TY,
   H4,ih,SG]
def ba (k:H) (b a:qZ5):=2*((al b).length+(al a).length)+(2*k+2)*a.length+4
lemma KI{m}(k:H) (c b:qZ5) (d:H0) (a:qZ1 (Z m)):
  (next (Sc (aj m)))^[ba k c b]
   (Y (cfg .reverse (aa (al c) (al b) (af k) d [] [] a)))=
   Y (cfg .ag (aa (al c) (al b) (af k) (al (c++b.map (k+·))++d) [] [] a)):=by
 let l:=al c
 let r:=al b
 let o:=(al (b.map (k+·))++d)
 have h₁:=NS l r (af k) d [] a
 rw [Sj] at h₁
 have h₂:=HA k l r.reverse [] d a
 rw [SN,Sj] at h₂
 change (next (Sc (aj m)))^[_] _=
  q .left l r (af k) ((al b).flatMap (gx k)++d) [] [] a at h₂
 rw [H5] at h₂
 have h₃:=eI (aj m) (bY m false) .left .rH .ag rfl rfl
  (aa l r (af k) o [] [] a) l o
 simp only [KZ] at h₃
 have h:=seq (seq h₁ h₂) h₃
 have e:r.length+1+mL k r.reverse+(2*l.length+2)=ba k c b:=by
  simp [mL,ba,l,r]
  omega
 rw [e] at h
 simpa only [bJ.oa,Sh,l,r,o] using h
lemma HL{n k:H}(c:k<=n) (b:a3 k) (a:a3 (n-k)):
    aB (gm c b a) = aB b ++ (aB a).map (k+·) := by
  unfold aB
  apply Tm (by simp; omega)
  intro i hi hj
  have d : i < n := by simpa using hi
  by_cases h : i < k
  · rw [List.getElem_append_left (by simpa using h)]
    simpa only [UH] using cS.BL c b a ⟨i,d⟩ h
  · rw [List.getElem_append_right (by simp; omega)]
    simpa only [TI, Vg, UH] using
      cS.BM c b a ⟨i,d⟩ (Uq h)
lemma Hx{n k:H}(f:k<=n) (b:a3 k) (a:a3 (n-k)):
  ba k (aB b) (aB a)<=2*n^2+2*n+4:=by
 have d:=b0.eC b
 have e:=b0.eC a
 have g:(aB a).length=n-k:=by simp [aB]
 unfold ba
 rw [g]
 have c:k+(n-k)=n:=by omega
 nlinarith only [d,e,congrArg (·^2) c,c,f,TX (k*(n-k))]
def Nc{m n k:H}(e:k<=n) (b:a3 k) (a:a3 (n-k))
  (d:H0) (c:qZ1 (Z m)):
  Sa (aC m).step
   (cfg .reverse (aa (al (aB b)) (al (aB a)) (af k) d [] [] c))
   (Y (cfg .ag (aa (al (aB b)) (al (aB a)) (af k)
    (al (aB (gm e b a))++d) [] [] c))) (2*n^2+2*n+4):=by
 refine⟨⟨_,?_⟩,Hx e b a⟩
 rw [HL]
 exact KI k (aB b) (aB a) d c
def Fh{m n k:H}{K L:Type}[DecidableEq K] (e:ah m ≃ K)
  (M:L->ay K L) (d:aN->L)
  (h:∀ s,s≠.ag->M (d s)=bW.bd e d (aj m s))
  (g:k<=n) (b:a3 k) (a:a3 (n-k)) (f:H0) (c:qZ1 (Z m)):
  Sa (Sc M)
   (cfg (d .reverse) (aa (al (aB b)) (al (aB a)) (af k) f [] [] c∘e.symm))
   (Y (cfg (d .ag) (aa (al (aB b)) (al (aB a)) (af k)
    (al (aB (gm g b a))++f) [] [] c∘e.symm))) (2*n^2+2*n+4):=
 bW.eY e d (aj m) M .ag rfl h _ _ rfl
  (Nc g b a f c)
end nj
end
section
namespace ka
open Turing Computability
open a7 (aQ ay af)
open bf (cfg)
open bJ (al)
open ch (aB)
open cS (a3 gm)
abbrev ah:=Z 15
abbrev ly:=f9.ak
abbrev vP:=nj.aN
inductive ak where
 | left (pc:ly) | right (pc:ly) | rO (pc:vP) | ag
 deriving DecidableEq,Fintype
def uu:f9.ah 6 ≃ ah where
 toFun
  | .inl .aw=>0 | .inl .aF=>1 | .inl .aO=>2
  | .inl .m5=>3 | .inl .kx=>4
  | .inl .aD=>5 | .inl .ao=>6 | .inl .tmp=>7 | .inl .iS=>8
  | .inr i=>![9,10,11,12,13,14] i
 invFun:=![.inl .aw,.inl .aF,.inl .aO,.inl .m5,.inl .kx,
  .inl .aD,.inl .ao,.inl .tmp,.inl .iS,.inr 0,.inr 1,.inr 2,.inr 3,.inr 4,.inr 5]
 left_inv:=by decide
 right_inv:=by decide
def uS:f9.ah 6 ≃ ah where
 toFun
  | .inl .aw=>0 | .inl .aF=>1 | .inl .aO=>9
  | .inl .m5=>10 | .inl .kx=>11
  | .inl .aD=>5 | .inl .ao=>6 | .inl .tmp=>7 | .inl .iS=>8
  | .inr i=>![2,3,4,12,13,14] i
 invFun:=![.inl .aw,.inl .aF,.inr 0,.inr 1,.inr 2,
  .inl .aD,.inl .ao,.inl .tmp,.inl .iS,.inl .aO,.inl .m5,.inl .kx,.inr 3,.inr 4,.inr 5]
 left_inv:=by decide
 right_inv:=by decide
def um:nj.ah 9 ≃ ah where
 toFun
  | .inl .left=>2 | .inl .right=>9 | .inl .lf=>3
  | .inl .out=>12 | .inl .rev=>13 | .inl .tmp=>14
  | .inr i=>![0,1,4,5,6,7,8,10,11] i
 invFun:=![.inr 0,.inr 1,.inl .left,.inl .lf,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6,
  .inl .right,.inr 7,.inr 8,.inl .out,.inl .rev,.inl .tmp]
 left_inv:=by decide
 right_inv:=by decide
def rI (a:ak->L):ly->L
 | .hit=>a (.right .aA) | l=>a (.left l)
def su (a:ak->L):ly->L
 | .hit=>a (.rO .reverse) | l=>a (.right l)
def rE (a:ak->L):vP->L
 | .ag=>a .ag | l=>a (.rO l)
def ax (a:ak->L):ak->ay ah L
 | .left l=>bW.bd uu (rI a) (f9.aj 6 l)
 | .right l=>bW.bd uS (su a) (f9.aj 6 l)
 | .rO l=>bW.bd um (rE a) (nj.aj 9 l)
 | .ag=>.halt
def aa (d:H0) (f e rw g:H) (b a c:H0):qZ1 ah:=
 ![d,[],b,af f,af e,[],[],[],[],a,af rw,af g,c,[],[]]
def BP (rw c:H) (a b:H0):qZ1 (Z 6):=
 ![a,af rw,af c,b,[],[]]
def CL (d c:H) (a b:H0):qZ1 (Z 6):=
 ![a,af d,af c,b,[],[]]
def BK (a:H0) (c rw b:H):qZ1 (Z 9):=
 ![a,[],af c,[],[],[],[],af rw,af b]
lemma KY (d:H0) (f e rw g:H) (b a c:H0):
  f9.aa ⟨d,f,e,BP rw g a c⟩ {aO:=b}∘uu.symm=
   aa d f e rw g b a c:=by
 funext j
 fin_cases j<;>rfl
lemma NX (d:H0) (f e rw g:H) (b a c:H0):
  f9.aa ⟨d,rw,g,CL f e b c⟩ {aO:=a}∘uS.symm=
   aa d f e rw g b a c:=by
 funext j
 fin_cases j<;>rfl
lemma KH (d:H0) (f e rw g:H) (b a c:H0):
  nj.aa b a (af f) c [] [] (BK d e rw g)∘um.symm=
   aa d f e rw g b a c:=by
 funext j
 fin_cases j<;>rfl
private def bj{X:Type*}{f:X->Option X}{x y z:X}{a b:H}
  (h:Sa f x (Y y) a)
  (g:Sa f y (Y z) b):Sa f x (Y z) (a+b):=by
 simpa only [Sk b a] using Sp f a b x y (Y z) h g
variable{L:Type}(M:L->ay ah L) (ab:ak->L)
 (ok:∀ l,l≠.ag->M (ab l)=ax ab l)
include ok in
def O6{n k a:H}(i:k<=n) (e:bP.c2)
  (c:a3 k) (b:a3 (n-k))
  (o:bP.dh? a k e=Y c)
  (p:bP.dh? (a+k) (n-k) e=Y b)
  (d:H0):
  Sa (Sc M)
   (cfg (ab (.left .aA)) (aa (b0.cC e) k a (n-k) (a+k) [] [] d))
   (Y (cfg (ab .ag) (aa (b0.cC e) k a (n-k) (a+k)
    (al (aB c)) (al (aB b)) (al (aB (gm i c b))++d))))
   (16*(b0.cC e).length+2*n^2+2*n+12):=by
 have s (l:ly) (h:l≠.hit):M (rI ab l)=
   bW.bd uu (rI ab) (f9.aj 6 l):=by
  cases l<;>first | contradiction | exact ok _ (by simp)
 have q (l:ly) (h:l≠.hit):M (su ab l)=
   bW.bd uS (su ab) (f9.aj 6 l):=by
  cases l<;>first | contradiction | exact ok _ (by simp)
 have r (l:vP) (h:l≠.ag):M (rE ab l)=
   bW.bd um (rE ab) (nj.aj 9 l):=by
  cases l<;>first | contradiction | exact ok _ (by simp)
 have j:=f9.z1 uu M (rI ab) s e c o
  (BP (n-k) (a+k) [] d) []
 have g:=f9.z1 uS M (su ab) q e b p
  (CL k a (al (aB c)) d) []
 have m:=nj.Fh um M (rE ab) r i c b d
  (BK (b0.cC e) a (n-k) (a+k))
 simp only [f9.pX,Sj,KY,rI] at j
 simp only [f9.pX,Sj,NX,su] at g
 simp only [KH,rE] at m
 have f:=bj (bj j g) m
 convert f using 1;omega
def Lo{n k a:H}(h:k<=n) (d:bP.c2)
 (c:a3 k) (b:a3 (n-k))
 (f:bP.dh? a k d=Y c)
 (g:bP.dh? (a+k) (n-k) d=Y b)
 (e:H0):=O6 (ax id) id (fun _ _=>rfl) h d c b f g e
lemma EZ{n:H}(A:cS.bx n)
  (c:bP.e3 n) (a:H) (b:a<=n+1):
  (b0.cC (bP.dk A c a b)).length<=(n+2)^4:=by
 have e:bP.k3 (bP.dk A c a b)<=(n+1)^2:=by
  rw [bP.AN]
  calc
   _<=∑ _i∈Tu a,(n+1):=by
    apply SQ
    intro i hi
    exact Nat.sub_le _ _
   _=a*(n+1):=by simp
   _<=(n+1)*(n+1):=So _ b
   _=_:=by ring
 have e':bP.k3 (bP.dk A c a b)<=(n+2)^2:=by nlinarith
 calc
  _<=bP.k3 (bP.dk A c a b)*(n+2)^2:=
   b0.Dv n _ (b0.zX A c a b)
  _<=(n+2)^2*(n+2)^2:=So _ e'
  _=_:=by ring
def Fj{E L:Type}[DecidableEq E] (M:L->ay (ah⊕E) L)
  (f:ak->L)
  (p:∀ l,l≠.ag->M (f l)=dV.dd f (ax id l))
  {n k a:H}(i:k<=n) (g:bP.c2)
  (d:a3 k) (c:a3 (n-k))
  (j:bP.dh? a k g=Y d)
  (m:bP.dh? (a+k) (n-k) g=Y c)
  (e:H0) (h:qZ1 E):
  let b:=fun l r o=>dV.aq
   (aa (b0.cC g) k a (n-k) (a+k) l r o) h
  Sa (Sc M)
   (cfg (f (.left .aA)) (b [] [] e))
   (Y (cfg (f .ag) (b (al (aB d)) (al (aB c))
    (al (aB (gm i d c))++e))))
   (16*(b0.cC g).length+2*n^2+2*n+12):=
 dV.j5 f h (ax id) M .ag rfl p _ _ rfl
  (Lo i g d c j m e)
end ka
end
section
namespace ew
open Turing Computability
open a7 (ay aQ af)
open bf (cfg)
open dV (aq dd)
open a9 (bR)
open e5 (bj b9)
open bJ (al)
open ch (aB)
open cS (a3 bx gm)
open ea (cost)
open eb (ju)
abbrev ah:=Z 15⊕Z 6
abbrev oD:=ka.ak
abbrev oB:=dF.ak
abbrev qi:=eb.aN
inductive ak where
 | split (s:oD) | bq (s:oB) | cE (s:qi)
 | hU | iU | kj | kk | ag
 deriving DecidableEq,Fintype
def oj:oD->ak
 | .ag=>.hU
 | s=>.split s
def j3:oB->ak
 | .ag=>.cE .compare
 | s=>.bq s
def mR:qi->ak
 | .ag=>.kj
 | s=>.cE s
def Oo:eJ.ah 0->ah
 | .inl .cD=>.inl 1
 | .inl .bm=>.inr 0
 | .inl .cV=>.inl 5
 | .inl .aO=>.inl 6
 | .inl .aD=>.inr 1
 | .inl .row=>.inl 7
 | .inl .cz=>.inl 8
 | .inl .kG=>.inl 13
 | .inr i=>![.inl 12,.inl 14,.inr 5,.inr 4] i
def iI:eJ.ah 0 ↪ ah:=⟨Oo,by decide⟩
def jR:eb.bU ah:=
 ⟨![.inl 12,.inr 4,.inr 2,.inr 3,.inl 1],by decide⟩
def aj:ak->ay ah ak
 | .split s=>dd oj (ka.ax id s)
 | .bq s=>cm.bd iI j3 (dF.aj 0 s)
 | .cE s=>eb.ax jR mR s
 | .hU=>bR (.inl 2) .hU .iU
 | .iU=>bR (.inl 9) .iU (.bq .ao)
 | .kj=>bR (.inl 12) .kj .kk
 | .kk=>bR (.inr 4) .kk .ag
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=.inl 0
 k₁:=.inr 2
 Γ _:=aQ
 Λ:=ak
 main:=.split (.left .aA)
 σ:=Bool
 initialState:=false
 m:=aj
structure cb where
 aw:H0
 bm:H0
 aD:H
 ao:H
 split:H
def load{m:H}(A:bx m) (b:bP.c2) (a k:H):cb:=
 ⟨b0.cC b,bX.aS A,m,a,k⟩
structure cn where
 left:H0:=[]
 right:H0:=[]
 b2:H0:=[]
 jc:H:=0
 nS:H0:=[]
 rF:H:=0
def aa (d:cb) (s:cn):qZ1 ah:=
 aq (ka.aa d.aw d.split d.ao (d.aD-d.split) (d.ao+d.split) s.left s.right s.b2)
  ![d.bm,af d.aD,s.nS,af s.rF,af s.jc,[]]
def aE{m:H}(r:a3 m):=al (aB r)
def ed{m:H}(A:bx m) (a:a3 m):cn:={nS:=aE a,rF:=cost A a}
def AV {m k : H} (b : k <= m) (A : bx m) (a : a3 m) (l : a3 k) (r : a3 (m-k)) : cn :=
 {ed A a with left:=aE l,right:=aE r,b2:=aE (gm b l r)}
def bH (m a:H):=16*a+dF.dH m+13*m^2+2*m+24
def H7 {m k a : H} (A : bx m) (f : k <= m) (c : bP.c2)
  (b:a3 m) (l:a3 k) (r:a3 (m-k)) (g:bP.dh? a k c=Y l)
  (i:bP.dh? (a+k) (m-k) c=Y r):
  let d:=load A c a k
  Sa aC.step (cfg (ak.split (.left .aA)) (aa d (ed A b)))
   (Y (cfg ak.hU (aa d (AV f A b l r))))
   (16*(b0.cC c).length+2*m^2+2*m+12):=by
 have j (s:oD) (h:s≠.ag):
   aj (oj s)=dd oj (ka.ax id s):=by
  cases s<;>first | rfl | contradiction
 let e:qZ1 (Z 6):=![bX.aS A,af m,aE b,af (cost A b),[],[]]
 have h:=ka.Fj aj oj j f c l r g i [] e
 simp only [Sj] at h
 exact h
lemma C2{m:H}(A:bx m) (b:bP.c2)
  (a k:H) (s:cn) (c:a3 m) (d:s.b2=aE c) (i:eJ.ah 0):
  aa (load A b a k) s (iI i)=
   dF.aa A c [] (fun _:Z 4=>[]) 0 0 s.jc i:=by
 cases i with
 | inl slot=>cases slot<;>rfl
 | inr j=>fin_cases j<;>first | rfl | exact d
lemma Db (d:cb) (s:cn) (v:H):
  Sb (aa d s) (.inr 4) (af v)=aa d {s with jc:=v}:=by
 funext j
 cases j with
 | inl q=>rfl
 | inr q=>fin_cases q<;>rfl
private def pU{m:H}(A:bx m) (b:bP.c2)
  (a k:H) (s:cn) (c:a3 m) (f:s.b2=aE c) (l:s.jc=0):
  let d:=load A b a k
  Sa aC.step (cfg (ak.bq .ao) (aa d s))
   (Y (cfg (ak.cE .compare) (aa d {s with jc:=cost A c}))) (dF.dH m):=by
  have g (j : oB) (h : j≠.ag) : aj (j3 j) =
      cm.bd iI j3 (dF.aj 0 j) := by
    cases j <;> first | rfl | contradiction
  let d := load A b a k
  have e := dF.wT (m:=0) A c [] (fun _ : Z 4 => []) 0
  simp only [Si] at e
  apply cm.run iI j3 (dF.aj 0) aj .ao .ag
    rfl g false false _ _ _ _ ?_ ?_ ?_ e
  · intro i
    simpa only [l] using C2 A b a k s c f i
  · intro i
    exact C2 A b a k {s with jc:=cost A c} c f i
  · intro j hj
    rw [<- Db]
    exact Ss ((hj (.inr 3)).symm) _ _
private def dT{m:H}(A:bx m) (s:cn) (a c:a3 m):cn:=
 {s with nS:=aE (ju (cost A) a c),rF:=cost A (ju (cost A) a c)}
lemma Ku (d:cb) (s:cn):
  eb.ic jR (aa d s)=
   aa d {s with nS:=s.b2,rF:=s.jc}:=by
 funext j
 cases j with
 | inl q=>rfl
 | inr q=>fin_cases q<;>rfl
def KL{m:H}(A:bx m) (d:cb) (s:cn) (a c:a3 m)
  (e:s.b2=aE c) (f:s.jc=cost A c) (g:s.nS=aE a) (k:s.rF=cost A a):
  Sa aC.step (cfg (ak.cE .compare) (aa d s))
   (Y (cfg ak.kj (aa d (dT A s a c)))) (8*m^2+8):=by
  have i : eb.cI aj jR mR := by
    intro j h; cases j <;> first | rfl | contradiction
  have h := eb.Fg aj jR mR i (aa d s)
    (cost A c) (cost A a) (congrArg af f) (congrArg af k) rfl c a e g
    (by rw [pow_two]; exact bV.lL A c)
    (by rw [pow_two]; exact bV.lL A a)
  have l : eb.result jR (aa d s) (cost A c) (cost A a) =
      aa d (dT A s a c) := by
    by_cases b : cost A c < cost A a
    · simp only [eb.result,dT,ju,if_pos b,Ku,e,f]
    · simp only [eb.result,dT,ju,if_neg b]
      cases s
      simp_all only
  rw [l] at h
  exact h
def tE (d:cb) (u v:cn) (j:ah) (b a8:ak) (w:H0)
  (c:aj b=bR j b a8) (e:aa d u j=w)
  (a:Sb (aa d u) j []=aa d v):
  Sa aC.step (cfg b (aa d u))
   (Y (cfg a8 (aa d v))) (w.length+1):=by
 have h:=a9.da aj j b a8 c (aa d u)
 rw [e,a] at h
 exact⟨⟨_,h⟩,le_rfl⟩
lemma HT (d:cb) (s:cn):
  Sb (aa d s) (.inl 2) []=aa d {s with left:=[]}:=by
 unfold aa
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 13).succ.succ) []=_
 simp only [ka.aa,Ua,<-TT,Tk]
lemma HU (d:cb) (s:cn):
  Sb (aa d s) (.inl 9) []=aa d {s with right:=[]}:=by
 unfold aa
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 6).succ.succ.succ.succ.succ.succ.succ.succ.succ) []=_
 simp only [ka.aa,Ua,<-TT,Tk]
lemma HS (d:cb) (s:cn):
  Sb (aa d s) (.inl 12) []=aa d {s with b2:=[]}:=by
 unfold aa
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) []=_
 simp only [ka.aa,Ua,<-TT,Tk]
def Hq (d:cb) (s:cn):
  Sa aC.step (cfg ak.hU (aa d s))
   (Y (cfg (ak.bq .ao) (aa d {s with left:=[],right:=[]})))
   (s.left.length+s.right.length+2):=by
 let a:cn:={s with left:=[]}
 have l:=tE d s a (.inl 2) .hU .iU s.left rfl rfl (HT d s)
 have r:=tE d a {a with right:=[]} (.inl 9) .iU (.bq .ao) s.right rfl rfl (HU d a)
 exact b9 (bj l r) (by omega)
def i1 (d:cb) (s:cn):
  Sa aC.step (cfg ak.kj (aa d s))
   (Y (cfg ak.ag (aa d {s with b2:=[],jc:=0})))
   (s.b2.length+s.jc+2):=by
 let a:cn:={s with b2:=[]}
 have l:=tE d s a (.inl 12) .kj .kk s.b2 rfl rfl (HS d s)
 have r:=tE d a {a with jc:=0} (.inr 4) .kk .ag (af s.jc) rfl rfl (Db d a 0)
 exact b9 (bj l r) (by simp only [af,Sn];omega)
def l6 (m:H):=dF.dH m+10*m^2+10
def C4{m:H}(A:bx m) (f:bP.c2) (a k:H)
  (b c:a3 m):
  let d:=load A f a k
  Sa aC.step
   (cfg (ak.bq .ao) (aa d {ed A b with b2:=aE c}))
   (Y (cfg ak.ag (aa d (ed A (ju (cost A) b c))))) (l6 m):=by
 let d:=load A f a k
 let s:cn:={ed A b with b2:=aE c}
 let t:cn:={s with jc:=cost A c}
 let v:=dT A t b c
 have g:=pU A f a k s c rfl rfl
 have h := KL A d t b c rfl rfl rfl rfl
 have e := i1 d v
 have j : (aE c).length <= m^2 := b0.eC c
 have i : cost A c <= m^2 := by rw [pow_two]; exact bV.lL A c
 apply b9 (bj (bj g h) e)
 change _+((aE c).length+cost A c+2)<=l6 m
 unfold l6
 omega
lemma FI {m k : H} (a : k <= m) (l : a3 k) (r : a3 (m-k)) :
  (aE l).length+(aE r).length <= m^2 := by
 apply (SJ (b0.eC l) (b0.eC r)).trans
 have b:=UC a
 nlinarith [TX (k*(m-k))]
def wA {m k a : H} (A : bx m) (h : k <= m) (e : bP.c2)
  (b : a3 m) (l : a3 k) (r : a3 (m-k)) (i : bP.dh? a k e=Y l)
  (j:bP.dh? (a+k) (m-k) e=Y r):
  let d:=load A e a k
  let c:=gm h l r
  Sa aC.step (cfg (ak.split (.left .aA)) (aa d (ed A b)))
   (Y (cfg ak.ag (aa d (ed A (ju (cost A) b c)))))
   (bH m (b0.cC e).length):=by
 let d:=load A e a k
 let c:=gm h l r
 let s:=AV h A b l r
 have f:=H7 A h e b l r i j
 have g:=Hq d s
 have n:=C4 A e a k b c
 apply b9 (bj (bj f g) n)
 change _+((aE l).length+(aE r).length+2)+l6 m<=_
 have o:=FI h l r
 unfold bH l6
 omega
def r6 {m k a : H} (A : bx m) (c : k <= m) (b : bP.c2)
  (i:a3 m) (e:List (a3 m)) (l:a3 k) (r:a3 (m-k)) (g:bP.dh? a k b=Y l)
  (h:bP.dh? (a+k) (m-k) b=Y r):
  let d:=load A b a k
  let f:=iN.cP (cost A) i
  Sa aC.step (cfg (ak.split (.left .aA)) (aa d (ed A (f e))))
   (Y (cfg ak.ag (aa d (ed A (f (e++[gm c l r]))))))
   (bH m (b0.cC b).length):=by
 dsimp only
 rw [eb.zS]
 exact wA A c b _ l r g h
def qJ{m:H}(b:cS.f6 m) (i:Z m):a3 m:=
 if hp:0 < i.val then
  let a:=b i.val hp i.isLt
  gm i.isLt.le a.1 a.2
 else Sq _
def jE{m:H}(b:cS.f6 m) (a:H):=
 ((Sr m).map (qJ b)).take a
lemma Iw{m:H}(A:bx m) (b:a3 m) (a:cS.f6 m):
  iN.cP (cost A) b (jE a m)=cS.gw A b a:=by
 unfold jE
 rw [List.take_of_length_le (by simp)]
 rfl
lemma MR {m k:H} (b:cS.f6 m) (c:0 < k) (a:k < m):
  jE b (k+1)=jE b k++
   [gm a.le (b k c a).1 (b k c a).2]:=by
 unfold jE
 have h:k<((Sr m).map (qJ b)).length:=by simpa using a
 have d:(Sr m)[k]'(by simpa using a)=⟨k,a⟩:=by
  apply Ty
  simp only [UJ,Fin.val_cast]
 rw [<-Uw h,Vg,d]
 simp [qJ,c]
def Fy {m k a:H} (A:bx m) (f:0 < k) (e:k < m)
  (c:bP.c2) (g:a3 m) (b:cS.f6 m)
  (i:bP.dh? a k c=Y (b k f e).1)
  (j:bP.dh? (a+k) (m-k) c=Y (b k f e).2):
  let h:=iN.cP (cost A) g
  let d:=load A c a k
  Sa aC.step
   (cfg (ak.split (.left .aA)) (aa d (ed A (h (jE b k)))))
   (Y (cfg ak.ag (aa d (ed A (h (jE b (k+1)))))))
   (bH m (b0.cC c).length):=by
 dsimp only
 rw [MR b f e]
 exact r6 A e.le c g (jE b k) _ _ i j
end ew
end
section
namespace lz
open Turing Computability
open a7 (ay aQ af)
open bf (cfg)
open ew (ah aa load ed aE l6)
open cS (bx a3)
open ea (cost)
open eb (ju)
abbrev zg:=jz.ak
abbrev oB:=ew.ak
inductive ak where
 | range (s:zg) | bq (s:oB) | ag
 deriving DecidableEq,Fintype
def Cy:jz.ah 0 ↪ ah:=
 ⟨fun s=>match s with
  | .inl .aD=>.inr 1 | .inl .c8=>.inl 1
  | .inl .tmp=>.inl 5 | .inl .aO=>.inl 12
  | .inr i=>Ta i,by decide⟩
def Cx:zg->ak | .ag=>.bq (.bq .ao) | s=>.range s
def j3:oB->ak | .ag=>.ag | s=>.bq s
def aj:ak->ay ah ak
 | .range s=>cm.bd Cy Cx (jz.ax 0 id s)
 | .bq s=>bW.bd (Sq ah) j3 (ew.aj s)
 | .ag=>.halt
abbrev aC:FinTM2 where
 K:=ah
 k₀:=.inr 1
 k₁:=.inr 2
 Γ _:=aQ
 Λ:=ak
 main:=.range .gK
 σ:=Bool
 initialState:=false
 m:=aj
def bH (m:H):=jz.ba m+l6 m
lemma MW (d:ew.cb) (s:ew.cn)
  (w:H0):
  Sb (aa d s) (.inl 12) w=aa d {s with b2:=w}:=by
 unfold aa
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15))
  ((0:Z 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) w=_
 simp only [ka.aa,Ua,<-TT,Tk]
private def xk{m:H}(A:bx m) (f:bP.c2) (a k:H) (e:a3 m):
  let d:=load A f a k
  Sa aC.step
      (cfg (ak.range .gK) (aa d (ed A e)))
      (Y (cfg (ak.bq (.bq .ao)) (aa d {ed A e with b2:=aE (Sq (Z m))})))
      (jz.ba m) := by
  let d := load A f a k
  let b := aa d (ed A e)
  let c := aa d {ed A e with b2:=aE (Sq (Z m))}
  apply cm.run Cy Cx (jz.ax 0 id) aj
    .gK .ag rfl
    (by intro l h; cases l <;> first | contradiction | rfl)
    false false (jz.aa (af m) [] [] [] Ta)
    (jz.aa (af m) [] [] (aE (Sq (Z m))) Ta) b c
  · intro i
    rcases i with s | i
    · cases s <;> rfl
    · exact Ta i
  · intro i
    rcases i with s | i
    · cases s <;> rfl
    · exact Ta i
  · intro q h
    have g : q≠.inl (12 : Z 15) := fun eq => h (.inl .aO) eq.symm
    change aa d {ed A e with b2:=aE (Sq (Z m))} q=aa d (ed A e) q
    rw [<- MW]
    exact Ss g _ _
  · have h := jz.xN m [] Ta
    simp only [Sj] at h
    exact h
def xN{m:H}(A:bx m) (c:bP.c2) (a k:H) (b:a3 m):
  let d:=load A c a k
  Sa aC.step
   (cfg (ak.range .gK) (aa d (ed A b)))
   (Y (cfg ak.ag (aa d (ed A (ju (cost A) b (Sq (Z m))))))) (bH m):=by
 let d:=load A c a k
 have h:=bW.eY (Sq ah) j3
  ew.aj aj .ag rfl
  (by intro l hl;cases l<;>first | contradiction | rfl) _ _ rfl
  (ew.C4 A c a k b (Sq (Z m)))
 exact e5.bj (xk A c a k b) h
end lz
end
section
namespace kN
open Turing Computability
open a7 (ay aQ af aL an)
open bf (cfg AddPorts cJ)
open dV (aq)
open cy (bB)
open a9 (bR)
open cS (bx a3 f6)
open ew (ah ed aE jE)
open ea (cost)
open iN (cP)
open eb (ju)
open e5 (bj b9)
open b3 (next)
abbrev ze:=lz.ak
abbrev oD:=ew.ak
inductive ak where
 | ao | aD | vw | sK | g9 | pA (s:ze)
 | cO | split (s:oD) | hU | iU | ag
 deriving DecidableEq,Fintype
def bY (a:Bool):AddPorts ah:=
 if a then⟨.inr 1,.inl 10,.inl 1,by decide,by decide,by decide⟩
 else⟨.inl 4,.inl 11,.inl 1,by decide,by decide,by decide⟩
def Bz:ze->ak | .ag=>.cO | s=>.pA s
def oj:oD->ak | .ag=>.cO | s=>.split s
def aj:ak->ay ah ak
 | .ao=>.peek (.inr 1) (fun _ x=>x.isSome) (.branch id (an .aD) (an .ag))
 | .aD=>cJ (bY true) .aD .vw
 | .vw=>bB (.inl 1) (.inr 1) .vw .sK
 | .sK=>cJ (bY false) .sK .g9
 | .g9=>bB (.inl 1) (.inl 4) .g9 (.pA (.range .gK))
 | .pA s=>bW.bd (Sq ah) Bz (lz.aj s)
 | .cO=>.pop (.inl 10) (fun b _=>b)
  (.push (.inl 3) (fun _=>aL) (.push (.inl 11) (fun _=>aL)
   (.peek (.inl 10) (fun _ x=>x.isSome)
    (.branch id (an (.split (.split (.left .aA)))) (an .hU)))))
 | .split s=>bW.bd (Sq ah) oj (ew.aj s)
 | .hU=>bR (.inl 3) .hU .iU
 | .iU=>bR (.inl 11) .iU .ag
 | .ag=>.halt
def aC:FinTM2 where
 K:=ah
 k₀:=.inr 1
 k₁:=.inr 2
 Γ _:=aQ
 Λ:=ak
 main:=.ao
 σ:=Bool
 initialState:=false
 m:=aj
structure hC where
 aw:H0
 bm:H0
 aD:H
 ao:H
 nS:H0
 bo:H
def k0{m:H}(A:bx m) (b:bP.c2) (a:H) (r:a3 m):hC:=
 ⟨b0.cC b,bX.aS A,m,a,aE r,cost A r⟩
def raw (d:hC) (u v w:H0):qZ1 ah:=
 aq ![d.aw,[],[],u,af d.ao,[],[],[],[],[],v,w,[],[],[]]
  ![d.bm,af d.aD,d.nS,af d.bo,[],[]]
def dm (d:hC) (k r t:H):=raw d (af k) (af r) (af t)
def lI{m:H}(A:bx m) (b:bP.c2) (a:H) (r:a3 m):=
 dm (k0 A b a r) 0 0 0
abbrev Run (s:ak) (b:qZ1 ah) (t:ak) (c:qZ1 ah) (a:H):=
 Sa aC.step (cfg s b) (Y (cfg t c)) a
lemma BQ (d:hC) (u v w:H0):raw d u v w (.inl 3)=u:=rfl
lemma ND (d:hC) (u v w:H0):raw d u v w (.inl 10)=v:=rfl
lemma CM (d:hC) (u v w:H0):raw d u v w (.inl 11)=w:=rfl
lemma Qm (d:hC) (u v w:H0):raw d u v w (.inr 1)=af d.aD:=rfl
lemma Dh (d:hC) (u v w z:H0):
  Sb (raw d u v w) (.inl 3) z=raw d z v w:=by
 unfold raw
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 12).succ.succ.succ) z=_
 simp only [Ua,<-TT,Tk]
lemma Dj (d:hC) (u v w z:H0):
  Sb (raw d u v w) (.inl 10) z=raw d u z w:=by
 unfold raw
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) z=_
 simp only [Ua,<-TT,Tk]
private lemma u1 (d:hC) (u v w z:H0):
  Sb (raw d u v w) (.inl 11) z=raw d u v z:=by
 unfold raw
 rw [dV.lO]
 congr 1
 change Sb (_:qZ1 (Z 15)) ((0:Z 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ) z=_
 simp only [Ua,<-TT,Tk]
def Ag (p:AddPorts ah) (a c a8:ak)
  (d:aj a=cJ p a c) (i:aj c=bB p.tmp p.src c a8)
  (b:qZ1 ah) (n:H) (o:b p.src=af n) (q:b p.dst=[]) (k:b p.tmp=[]):
  Run a b a8 (Sb b p.dst (af n)) (2*n+2):=by
 have f:p.aq b (af n) [] []=b:=by
  funext j
  by_cases l:j=p.src
  · subst j;simp [o]
  by_cases g:j=p.dst
  · subst j;simp [q]
  by_cases m:j=p.tmp
  · subst j;simp [k]
  exact bf.lN p b _ _ _ l g m
 have e:p.aq b (af n) (af n) []=Sb b p.dst (af n):=by
  conv_rhs=>rw [<-f]
  simp
 have h:=bf.hY aj p a c a8 d i b n
 rw [f,e] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def Gu (d:hC):Run .aD (dm d 0 0 0) (.pA (.range .gK))
  (dm d 0 d.aD d.ao) ((2*d.aD+2)+(2*d.ao+2)):=by
 have w:=Ag (bY true) .aD .vw .sK rfl rfl (dm d 0 0 0) d.aD rfl rfl rfl
 have a:=Ag (bY false) .sK .g9 (.pA (.range .gK)) rfl rfl
  (dm d 0 d.aD 0) d.ao rfl rfl rfl
 change Run _ _ _ (Sb (raw d _ _ _) (.inl 10) _) _ at w
 change Run _ _ _ (Sb (raw d _ _ _) (.inl 11) _) _ at a
 rw [Dj] at w
 rw [u1] at a
 exact bj w a
def AY (d:hC):
  Run .ao (dm d 0 0 0) (if d.aD=0 then .ag else .aD) (dm d 0 0 0) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Sc aj (cfg ak.ao (raw d [] [] []))=_
 cases h:d.aD<;>simp [cfg,Sc,aj,Sd,an,Qm,h,af,Sg]<;>rfl
lemma D8 (d:hC) (u v w:H0):
  Sc aj (cfg ak.cO (raw d u (aL::v) w))=
   Y (cfg (if v.isEmpty then ak.hU else .split (.split (.left .aA)))
    (raw d (aL::u) v (aL::w))):=by
 cases v<;>simp [cfg,Sc,aj,Sd,an,ND,BQ,CM,Dj,Dh,u1]
def zJ (d:hC) (k r t:H):
  Run .cO (dm d k (r+1) t)
   (if r=0 then ak.hU else .split (.split (.left .aA))) (dm d (k+1) r (t+1)) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Sc aj (cfg ak.cO (dm d k (r+1) t))=_
 have h:=D8 d (af k) (af r) (af t)
 cases r<;>simp only [dm,af,Sg,Uu,List.isEmpty_nil,
  List.isEmpty_cons,if_true,if_false,Ur,reduceCtorEq] at h ⊢<;>exact h
def F0 (d:hC) (k t:H):Run .hU (dm d k 0 t) .ag (dm d 0 0 0) (k+t+2):=by
 have l:=a9.da aj (.inl 3) .hU .iU rfl (dm d k 0 t)
 have r:=a9.da aj (.inl 11) .iU .ag rfl (dm d 0 0 t)
 simp only [dm,BQ,CM,Dh,u1,af,Sn] at l r
 have h₁:Run .hU (dm d k 0 t) .iU (dm d 0 0 t) (k+1):=⟨⟨_,l⟩,le_rfl⟩
 have h₂:Run .iU (dm d 0 0 t) .ag (dm d 0 0 0) (t+1):=⟨⟨_,r⟩,le_rfl⟩
 exact b9 (bj h₁ h₂) (by omega)
abbrev sU{m:H}(b:bP.c2) (a:H) (c:f6 m):=
 ∀ (k:H) (hp:0 < k) (hk:k < m),
  bP.dh? a k b=Y (c k hp hk).1∧
  bP.dh? (a+k) (m-k) b=Y (c k hp hk).2
def m3{m:H}(A:bx m) (c:a3 m) (b:f6 m) (a:H):=
 cP (cost A) c (jE b a)
lemma Il {m:H} (h:0 < m) (a:f6 m):
  jE a 1=[Sq (Z m)]:=by
 unfold jE
 have c:0<((Sr m).map (ew.qJ a)).length:=by simpa using h
 have b:(Sr m)[0]'(by simpa using h)=⟨0,h⟩:=by
  apply Ty
  simp only [UJ,Fin.val_cast]
 rw [<-Uw c,Vg,b]
 simp [ew.qJ]
lemma Ex {m:H} (h:0 < m) (A:bx m) (a:a3 m) (b:f6 m):
  m3 A a b 1=ju (cost A) a (Sq (Z m)):=by
 unfold m3
 rw [Il h]
 have c:=eb.zS (cost A) a (Sq (Z m)) []
 simpa [iN.cP] using c
def Kh {m:H} (h:0 < m) (A:bx m) (b:bP.c2)
  (a:H) (c:a3 m) (d:f6 m):
  Run (.pA (.range .gK)) (dm (k0 A b a c) 0 m a) .cO
   (dm (k0 A b a (m3 A c d 1)) 0 m a) (lz.bH m):=by
 rw [Ex h]
 exact bW.eY (Sq ah) Bz lz.aj aj
  .ag rfl (by intro j hj;cases j<;>first | contradiction | rfl) _ _ rfl
  (lz.xN A b a 0 c)
def O4 {m k:H} (e:0 < k) (d:k < m) (A:bx m)
  (b:bP.c2) (a:H) (f:a3 m) (c:f6 m) (g:sU b a c):
  Run (.split (.split (.left .aA))) (dm (k0 A b a (m3 A f c k)) k (m-k) (a+k)) .cO
   (dm (k0 A b a (m3 A f c (k+1))) k (m-k) (a+k))
   (ew.bH m (b0.cC b).length):=
 bW.eY (Sq ah) oj ew.aj aj
  .ag rfl (by intro j hj;cases j<;>first | contradiction | rfl) _ _ rfl
  (ew.Fy A e d b f c (g k e d).1 (g k e d).2)
def lU (m a b c:H):=c*(1+ew.bH m b)+(2*m+a+2)
def bH (m a b:H):=1+((2*m+2)+(2*a+2))+lz.bH m+lU m a b m
def Lh{m:H}(A:bx m) (h:bP.c2) (a:H) (g:a3 m)
  (f:f6 m) (s:sU h a f) (e k:H) (v:k+(e+1)=m):
  let b:=fun i=>k0 A h a (m3 A g f i)
  let d:=(b0.cC h).length
  Run .cO (dm (b (k+1)) k (e+1) (a+k)) .ag
   (lI A h a (cS.gw A g f)) (lU m a d (e+1)):=by
 dsimp only
 induction e generalizing k with
 | zero=>
  have o:k+1=m:=by omega
  have q:m3 A g f (k+1)=cS.gw A g f:=by
   rw [o];exact ew.Iw A g f
  rw [q]
  let b:=k0 A h a (cS.gw A g f)
  have c:=zJ b k 0 (a+k)
  simp only [if_true] at c
  have j:=F0 b (k+1) ((a+k)+1)
  exact b9 (bj c j) (by unfold lU;omega)
 | succ r ih=>
  let b:=fun i=>k0 A h a (m3 A g f i)
  let d:=(b0.cC h).length
  let B:=ew.bH m d
  have t:k+1 < m:=by omega
  have u:m-(k+1)=r+1:=by omega
  have p:(a+k)+1=a+(k+1):=by omega
  have c:=zJ (b (k+1)) k (r+1) (a+k)
  simp only [Ur,if_false,p] at c
  have n:=O4 (k:=k+1) (by omega) t A h a g f s
  rw [u] at n
  have l:=ih (k+1) (by omega)
  apply b9 (bj (bj c n) l)
  change (1+B)+(lU m a d (r+1))<=lU m a d (r+1+1)
  unfold lU
  simp only [SF]
  dsimp only [B]
  omega
def wD{m:H}(A:bx m) (c:bP.c2) (a:H)
  (d:a3 m) (e:f6 m) (k:sU c a e):
  Run .ao (lI A c a d) .ag (lI A c a (cS.gw A d e))
   (bH m a (b0.cC c).length):=by
 cases m with
 | zero=>
  have j:cS.gw A d e=d:=Subsingleton.elim _ _
  rw [j]
  have h:=AY (k0 A c a d)
  exact b9 h (by unfold bH;omega)
 | succ n=>
  let m:=n+1
  let b:=k0 A c a d
  have g:=AY b
  change Run .ao (lI A c a d) .aD (dm b 0 0 0) 1 at g
  have l:=Gu b
  have f:=Kh (by omega) A c a d e
  have i:=Lh A c a d e k n 0 (by omega)
  exact bj (bj (bj g l) f) i
def EY{n m a:H}(A:bx n) (b:bP.e3 n) (e:a+m<=n)
  (c:H) (d:c<=n+1) (o:m<=c):
  let g:=cS.dN A a m e
  let f:=bP.dk A b c d
  Run .ao (lI g f a (b a m e)) .ag
   (lI g f a (cS.eX A b a m e)) (bH m a ((n+2)^4)):=by
 dsimp only
 let i:f6 m:=fun k hp hk=>
  (cS.eX A b a k (by omega),cS.eX A b (a+k) (m-k) (by omega))
 have l:sU (bP.dk A b c d) a i:=by
  intro k hp hk
  exact⟨bP.rJ A b c d a k (by omega) (by omega),
   bP.rJ A b c d (a+k) (m-k) (by omega) (by omega)⟩
 have h:=wD (cS.dN A a m e) (bP.dk A b c d) a
  (b a m e) i l
 rw [cS.eX]
 apply b9 h
 have j:=ka.EZ A b c d
 unfold bH lU ew.bH
 gcongr
lemma EX{n m a:H}(b:a+m<=n):
  bH m a ((n+2)^4)<=100*(n+2)^5:=by
 have c:m<=n:=by omega
 have d:a<=n:=by omega
 calc
  bH m a ((n+2)^4)<=bH n n ((n+2)^4):=by
   unfold bH lU lz.bH jz.ba
    ew.l6 ew.bH dF.dH
   gcongr
  _<=100*(n+2)^5:=by
   unfold bH lU lz.bH jz.ba
    ew.l6 ew.bH dF.dH
   ring_nf
   omega
end kN
end
section
namespace mn
open Turing Computability
open a7 (aQ ay af an)
open bf (AddPorts cfg)
open bJ (al a0)
open b3 (next)
inductive bb where | aI | aD | ao | tmp | aO
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aI,.aD,.ao,.tmp,.aO}
 complete:=by intro x;cases x<;>simp
inductive Part where | aI | ao | aD
 deriving DecidableEq
instance:Fintype Part where
 elems:={.aI,.ao,.aD}
 complete:=by intro x;cases x<;>simp
inductive ak where | aA (cL:Part) | aR (cL:Part) | u8 | vx | ag
 deriving DecidableEq,Fintype
abbrev ah (m:H):=bb⊕Z m
def source:Part->bb
 | .aI=>.aI | .ao=>.ao | .aD=>.aD
def aM (m:H) (a:Part):AddPorts (ah m) where
 src:=.inl (source a)
 dst:=.inl .aO
 tmp:=.inl .tmp
 sd:=by cases a<;>simp [source]
 ts:=by cases a<;>simp [source]
 td:=by simp
def kz:Part->ak
 | .aI=>.u8 | .ao=>.vx | .aD=>.ag
def ax{L:Type}(m:H) (a:ak->L):ak->ay (ah m) L
 | .aA p=>ck.dB (aM m p) (a (.aA p)) (a (.aR p))
 | .aR p=>ck.dW (aM m p) (a (.aR p)) (a (kz p))
 | .u8=>.push (.inl .aO) (fun _=>.comma) (an (a (.aA .ao)))
 | .vx=>.push (.inl .aO) (fun _=>.comma) (an (a (.aA .aD)))
 | .ag=>.halt
def cI{m:H}{L:Type}(M:L->ay (ah m) L) (a:ak->L):=
 ∀ l,l≠.ag->M (a l)=ax m a l
def aa{m:H}(f d e a b:H0) (c:qZ1 (Z m)):qZ1 (ah m)
 | .inl .aI=>f | .inl .aD=>d | .inl .ao=>e
 | .inl .tmp=>a | .inl .aO=>b | .inr i=>c i
def aE (p:Part) (b c a:H0):=
 match p with | .aI=>b | .aD=>c | .ao=>a
private lemma o8{m}(p:Part) (r w a b out':H0) (c:qZ1 (Z m)):
  (aM m p).aq (aa r w a [] b c) (aE p r w a) out' []=aa r w a [] out' c:=by
 cases p<;>funext k<;>rcases k with s | i
 all_goals first | cases s<;>rfl | rfl
@[simp] private lemma A8{m}(r w a tmp out:H0) (ai:qZ1 (Z m)):
 aa r w a tmp out ai (.inl .aO)=out:=rfl
@[simp] private lemma u0{m}(r w a tmp out:H0) (ai:qZ1 (Z m)) (z:H0):
  Sb (aa r w a tmp out ai) (.inl .aO) z=aa r w a tmp z ai:=by
 funext k
 rcases k with s | i
 · cases s<;>rfl
 · rfl
private lemma a4{X:Type*}{f:X->X}{a b c:X}{i j:H}
  (h:f^[i] a=b) (k:f^[j] b=c):f^[i+j] a=c:=by
 rw [Sk i j,Sf,h,k]
variable{m:H}{L:Type}(M:L->ay (ah m) L) (ab:ak->L)
 (ok:cI M ab) (ai:qZ1 (Z m))
include ok in
lemma hY (p:Part) (r w a b:H0):
  (next (Sc M))^[2*(aE p r w a).length+2]
   (Y (cfg (ab (.aA p)) (aa r w a [] b ai)))=
   Y (cfg (ab (kz p)) (aa r w a [] (aE p r w a++b) ai)):=by
 have h:=ck.eI M (aM m p) (ab (.aA p)) (ab (.aR p))
  (ab (kz p)) (ok _ (by simp)) (ok _ (by simp)) (aa r w a [] b ai) (aE p r w a) b
 simpa only [o8] using h
include ok in
lemma Pa (r w a b:H0):
  (next (Sc M))^[1] (Y (cfg (ab .u8) (aa r w a [] b ai)))=
   Y (cfg (ab (.aA .ao)) (aa r w a [] (.comma::b) ai)):=by
 simp [next,cfg,Sc,ok .u8 (by decide),ax,Sd,an]
include ok in
lemma Qn (r w a b:H0):
  (next (Sc M))^[1] (Y (cfg (ab .vx) (aa r w a [] b ai)))=
   Y (cfg (ab (.aA .aD)) (aa r w a [] (.comma::b) ai)):=by
 simp [next,cfg,Sc,ok .vx (by decide),ax,Sd,an]
def ba (c a:H) (b:qZ5):=2*(al b).length+2*a+2*c+8
include ok in
lemma wC (d c:H) (b:qZ5) (a:H0):
  (next (Sc M))^[ba d c b]
   (Y (cfg (ab (.aA .aI)) (aa (al b) (af d) (af c) [] a ai)))=
   Y (cfg (ab .ag) (aa (al b) (af d) (af c) []
    (a0 d++a0 c++al b++a) ai)):=by
 have h₁:=hY M ab ok ai .aI (al b) (af d) (af c) a
 have h₂:=Pa M ab ok ai (al b) (af d) (af c) (al b++a)
 have h₃:=hY M ab ok ai .ao (al b) (af d) (af c) (.comma::(al b++a))
 have h₄:=Qn M ab ok ai (al b) (af d) (af c) (af c++.comma::(al b++a))
 have h₅:=hY M ab ok ai .aD (al b) (af d) (af c) (.comma::(af c++.comma::(al b++a)))
 have h:=a4 (a4 (a4 (a4 h₁ h₂) h₃) h₄) h₅
 simp only [aE,af,Sn] at h
 have e:2*(al b).length+2+1+(2*c+2)+1+(2*d+2)=ba d c b:=by
  unfold ba
  omega
 rw [e] at h
 simpa only [kz,a0,af,Sh,SV,TZ,UA] using h
abbrev aC (m:H):FinTM2 where
 K:=ah m
 k₀:=.inl .aI
 k₁:=.inl .aO
 Γ _:=aQ
 Λ:=ak
 main:=.aA .aI
 σ:=Bool
 initialState:=false
 m:=ax m id
def wD (b c:H) (d:qZ5) (a:H0) (e:qZ1 (Z m)):
  Sa (aC m).step
   (cfg (ak.aA .aI) (aa (al d) (af b) (af c) [] a e))
   (Y (cfg ak.ag (aa (al d) (af b) (af c) []
    (a0 b++a0 c++al d++a) e))) (ba b c d):=
 ⟨⟨_,wC (ax m id) id (fun _ _=>rfl) e b c d a⟩,le_rfl⟩
def yi{n b:H}(c:qZ3 b) (d:H)
  (g:b<=n) (i:d<=n) (a:H0) (e:qZ1 (Z m)):
  Sa (aC m).step
   (cfg (ak.aA .aI) (aa (al (ch.aB c)) (af b) (af d) [] a e))
   (Y (cfg ak.ag (aa (al (ch.aB c)) (af b) (af d) []
    (b0.fa d c++a) e))) (2*n^2+4*n+8):=by
 have h:=wD b d (ch.aB c) a e
 refine{h with steps_le_m:=h.steps_le_m.trans ?_}
 have f:=b0.eC c
 unfold ba
 nlinarith
end mn
end
section
namespace eu
open Turing Computability
open a7 (aQ ay af an)
open bf (cfg AddPorts)
open bJ (al)
open ch (aB)
open cS (a3)
open b0 (fa kC cC)
open e5 (bj b9)
inductive bb where | aD | ao | cG | bo | row | aw | tmp
 deriving DecidableEq
instance:Fintype bb where
 elems:={.aD,.ao,.cG,.bo,.row,.aw,.tmp}
 complete:=by intro x;cases x<;>simp
abbrev ah (E:Type):=bb⊕E
abbrev zB:=mn.ak
inductive ak (Q:Type) where
 | aK | gw (q:Q) | dO (q:zB) | o2 | kk
 | nD | tl | dx | ag
 deriving DecidableEq,Fintype
def aa{E:Type}[DecidableEq E] (w a:H) (g:H0) (d:H)
  (c f b:H0) (e:qZ1 E):qZ1 (ah E)
 | .inl .aD=>af w | .inl .ao=>af a | .inl .cG=>g
 | .inl .bo=>af d | .inl .row=>c | .inl .aw=>f
 | .inl .tmp=>b | .inr i=>e i
def ov (E:Type):mn.ah 0 ↪ ah E:=
 ⟨fun q=>match q with
  | .inl .aI=>.inl .cG | .inl .aD=>.inl .aD | .inl .ao=>.inl .ao
  | .inl .tmp=>.inl .tmp | .inl .aO=>.inl .row | .inr i=>Ta i,
    by intro x y h; rcases x with x|x <;> rcases y with y|y
       · cases x <;> cases y <;> simp_all
       · exact Ta y
       · exact Ta x
       · exact Ta x⟩
def oc (E:Type):AddPorts (ah E):=
 ⟨.inl .row,.inl .aw,.inl .tmp,by simp,by simp,by simp⟩
def DK (a:ak Q->L):zB->L
 | .ag=>a .o2 | q=>a (.dO q)
def tu [DecidableEq Q] (b:ak Q->L) (a:Q) (q:Q):L:=
 if q=a then b (.dO (.aA .aI)) else b (.gw q)
def ax{Q L:Type}[DecidableEq Q] (E:Type) [DecidableEq E] (c:Q->ay (ah E) Q)
  (d b:Q) (a:ak Q->L):ak Q->ay (ah E) L
 | .aK=>d1.dA (.inl .ao) (a (.gw d)) (a .nD)
 | .gw q=>bW.bd (Sq (ah E)) (tu a b) (c q)
 | .dO q=>cm.bd (ov E) (DK a) (mn.ax 0 id q)
 | .o2=>a9.bR (.inl .cG) (a .o2) (a .kk)
 | .kk=>a9.bR (.inl .bo) (a .kk) (a .aK)
 | .nD=>ck.dB (oc E) (a .nD) (a .tl)
 | .tl=>ck.dW (oc E) (a .tl) (a .dx)
 | .dx=>a9.bR (.inl .row) (a .dx) (a .ag)
 | .ag=>.halt
def cI{Q L:Type}[DecidableEq Q]{E:Type}[DecidableEq E] (c:Q->ay (ah E) Q) (d a:Q)
  (M:L->ay (ah E) L) (b:ak Q->L):=
 ∀ q,q≠.ag->M (b q)=ax E c d a b q
@[simp] private lemma P5{E:Type}[DecidableEq E] (w a:H) (r z:H0) (p:H) (row tab tmp:H0) (ai:qZ1 E):
  Sb (aa w a r p row tab tmp ai) (.inl .cG) z=aa w a z p row tab tmp ai:=by
 funext q;rcases q with q|i
 · cases q<;>rfl
 · rfl
@[simp] private lemma P4{E:Type}[DecidableEq E] (w a:H) (r:H0) (p:H) (row tab tmp:H0) (ai:qZ1 E):
  Sb (aa w a r p row tab tmp ai) (.inl .bo) []=aa w a r 0 row tab tmp ai:=by
 funext q;rcases q with q|i
 · cases q<;>rfl
 · rfl
@[simp] private lemma P7{E:Type}[DecidableEq E] (w a b:H) (r:H0) (p:H) (row tab tmp:H0) (ai:qZ1 E):
  Sb (aa w a r p row tab tmp ai) (.inl .ao) (af b)=aa w b r p row tab tmp ai:=by
 funext q;rcases q with q|i
 · cases q<;>rfl
 · rfl
@[simp] private lemma P6{E:Type}[DecidableEq E] (w a:H) (r:H0) (p:H) (row out tab tmp:H0) (ai:qZ1 E):
  Sb (aa w a r p row tab tmp ai) (.inl .row) out=aa w a r p out tab tmp ai:=by
 funext q;rcases q with q|i
 · cases q<;>rfl
 · rfl
variable{Q L:Type}[DecidableEq Q]{E:Type}[DecidableEq E]
 (bn:Q->ay (ah E) Q) (aH ret:Q)
 (M:L->ay (ah E) L) (pc:ak Q->L)
 (ok:cI bn aH ret M pc)
 (aw:H0) (ai:qZ1 E)
include ok in
def Qw{n m:H}(f:m<=n) (a:H) (e:a<=n) (c:a3 m) (d:H) (b:H0):
  Sa (Sc M)
   (cfg (pc (.dO (.aA .aI))) (aa m a (al (aB c)) d b aw [] ai))
   (Y (cfg (pc .o2) (aa m a (al (aB c)) d (fa a c++b) aw [] ai)))
   (2*n^2+4*n+8):=by
  apply cm.run (ov E) (DK pc) (mn.ax 0 id) M
    (.aA .aI) .ag rfl
    (by intro q h; cases q <;> first | contradiction | exact ok _ (by simp))
    false false
    (mn.aa (al (aB c)) (af m) (af a) [] b Ta)
    (mn.aa (al (aB c)) (af m) (af a) [] (fa a c++b) Ta) _ _
  · intro q; rcases q with q|q
    · cases q <;> rfl
    · exact Ta q
  · intro q; rcases q with q|q
    · cases q <;> rfl
    · exact Ta q
  · intro q h; rcases q with q|q
    · cases q <;> first | exact Ui (h (.inl .aO) rfl) | rfl
    · rfl
  · exact mn.yi c a f e b Ta
include ok in
def F5 (m a:H) (r:H0) (c:H) (b:H0):
  Sa (Sc M)
   (cfg (pc .o2) (aa m a r c b aw [] ai))
   (Y (cfg (pc .aK) (aa m a [] 0 b aw [] ai))) (r.length+c+2):=by
 have h:=a9.da M (.inl .cG) (pc .o2) (pc .kk)
  (ok _ (by simp)) (aa m a r c b aw [] ai)
 have j:=a9.da M (.inl .bo) (pc .kk) (pc .aK)
  (ok _ (by simp)) (aa m a [] c b aw [] ai)
 rw [P5] at h
 rw [P4] at j
 have e:(aa m a r c b aw [] ai (.inl .cG)).length=r.length:=rfl
 have f:(aa m a [] c b aw [] ai (.inl .bo)).length=c:=by simp [aa,af]
 rw [e] at h
 rw [f] at j
 have d:=bj (⟨⟨_,h⟩,le_rfl⟩:Sa (Sc M) _ _ (r.length+1))
  (⟨⟨_,j⟩,le_rfl⟩:Sa (Sc M) _ _ (c+1))
 exact b9 d (by omega)
include ok in
def ma (m a:H) (b:H0):
  Sa (Sc M)
   (cfg (pc .aK) (aa m (a+1) [] 0 b aw [] ai))
   (Y (cfg (pc (.gw aH)) (aa m a [] 0 b aw [] ai))) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Sc M (cfg (pc .aK) (aa m (a+1) [] 0 b aw [] ai))=_
 simp [cfg,Sc,ok .aK (by simp),ax,
  d1.dA,Sd,an,af,Sg,aa]
 exact P7 m (a+1) a [] 0 b aw [] ai
include ok in
def os (m:H) (a:H0):
  Sa (Sc M)
   (cfg (pc .aK) (aa m 0 [] 0 a aw [] ai))
   (Y (cfg (pc .nD) (aa m 0 [] 0 a aw [] ai))) 1:=by
 refine⟨⟨1,?_⟩,le_rfl⟩
 change Sc M (cfg (pc .aK) (aa m 0 [] 0 a aw [] ai))=_
 simp [cfg,Sc,ok .aK (by simp),ax,
  d1.dA,Sd,an,af,aa]
def l5{m:H}(a:H->a3 m):qZ1 H
 | 0=>[]
 | count+1=>l5 a count++fa count (a count)
def r0 (n T:H):=T+4*n^2+4*n+11
include ok in
def Li{n m g:H}(p:m<=n) (v:g<=n+1)
  (e:H->a3 m) (h:H->H) (o:∀ a<g,h a≤n^2) (T:H)
  (q:∀ a<g,∀ d,Sa (Sc M)
   (cfg (pc (.gw aH)) (aa m a [] 0 d aw [] ai))
   (Y (cfg (pc (.dO (.aA .aI))) (aa m a (al (aB (e a))) (h a) d aw [] ai))) T)
  (b:H) (t:b<=g) (d:H0):
  Sa (Sc M)
   (cfg (pc .aK) (aa m b [] 0 d aw [] ai))
   (Y (cfg (pc .nD) (aa m 0 [] 0 (l5 e b++d) aw [] ai)))
   (b*r0 n T+1):=by
 induction b generalizing d with
 | zero=>simpa only [l5,UA,UI,Si] using os bn aH ret M pc ok aw ai m d
 | succ b ih=>
  have i:b<g:=by omega
  have l:b<=n:=by omega
  have s:=ma bn aH ret M pc ok aw ai m b d
  have c:=q b i d
  have w:=Qw bn aH ret M pc ok aw ai p b l (e b) (h b) d
  have z:=F5 bn aH ret M pc ok aw ai m b (al (aB (e b))) (h b)
   (fa b (e b)++d)
  have first:=bj (bj (bj s c) w) z
  have r:=b0.eC (e b)
  have u:=o b i
  have k:Sa (Sc M) _ _ (r0 n T):=b9 first (by unfold r0;nlinarith)
  have f:=ih (by omega) (fa b (e b)++d)
  have j:=bj k f
  simp only [l5,Sh] at j ⊢
  exact b9 j (by rw [SF];omega)
include ok in
def Gh (m:H) (a:H0):
  Sa (Sc M)
   (cfg (pc .nD) (aa m 0 [] 0 a aw [] ai))
   (Y (cfg (pc .ag) (aa m 0 [] 0 [] (a++aw) [] ai))) (3*a.length+3):=by
 have b (src dst:H0):
   (oc E).aq (aa m 0 [] 0 a aw [] ai) src dst []=aa m 0 [] 0 src dst [] ai:=by
  funext q;rcases q with q|q
  · cases q<;>rfl
  · rfl
 have c:=ck.eI M (oc E) (pc .nD) (pc .tl) (pc .dx)
  (ok _ (by simp)) (ok _ (by simp)) (aa m 0 [] 0 a aw [] ai) a aw
 simp only [b] at c
 have z:=a9.da M (.inl .row) (pc .dx) (pc .ag)
  (ok _ (by simp)) (aa m 0 [] 0 a (a++aw) [] ai)
 rw [P6] at z
 have d:(aa m 0 [] 0 a (a++aw) [] ai (.inl .row)).length=a.length:=rfl
 rw [d] at z
 have h:=bj (⟨⟨_,c⟩,le_rfl⟩:Sa (Sc M) _ _ (2*a.length+2))
  (⟨⟨_,z⟩,le_rfl⟩:Sa (Sc M) _ _ (a.length+1))
 exact b9 h (by omega)
lemma N8{m:H}(d:H->a3 m) (b:H):
  l5 d b=(Sx b).flatMap (fun a=>fa a (d a)):=by
 induction b with
 | zero=>rfl
 | succ c ih=>simp [l5,Tj,ih]
lemma yu{m:H}(c:H->a3 m) (b:H):
  l5 c b=kC ⟨m,St (fun a:Z b=>c a.val)⟩:=by
 rw [N8]
 have d (xs:qZ5):xs.flatMap (fun a=>fa a (c a))=
   (xs.map (fun a=>fa a (c a))).flatten:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [ih]
 rw [d]
 unfold kC
 congr 1
 apply Tm (by simp)
 simp
lemma N9{n m b:H}(e:m<=n) (d:b<=n+1) (c:H->a3 m):
  (l5 c b).length<=b*(n+2)^2:=by
 rw [yu]
 have h:=b0.CT n ⟨m,St (fun a:Z b=>c a.val)⟩ e
  (by simpa using d)
 simpa only [TI] using h
def iG (n a T:H):=a*(r0 n T+3*(n+2)^2)+4
include ok in
def Oa{n m b:H}(i:m<=n) (g:b<=n+1)
  (d:H->a3 m) (f:H->H) (j:∀ a<b,f a≤n^2) (T:H)
  (k:∀ a<b,∀ out,Sa (Sc M)
   (cfg (pc (.gw aH)) (aa m a [] 0 out aw [] ai))
   (Y (cfg (pc (.dO (.aA .aI))) (aa m a (al (aB (d a))) (f a) out aw [] ai))) T):
  Sa (Sc M)
   (cfg (pc .aK) (aa m b [] 0 [] aw [] ai))
   (Y (cfg (pc .ag) (aa m 0 [] 0 []
    (kC ⟨m,St (fun a:Z b=>d a.val)⟩++aw) [] ai))) (iG n b T):=by
 have l:=Li bn aH ret M pc ok aw ai i g d f j T k b le_rfl []
 simp only [Sj] at l
 have c:=Gh bn aH ret M pc ok aw ai m (l5 d b)
 have h:=bj l c
 rw [yu] at h
 apply b9 h
 have e:=N9 i g d
 rw [yu] at e
 unfold iG
 nlinarith
end eu
end
section
namespace jy
open Computability Turing
open a7 (aQ ay af aL an)
open bf (cfg AddPorts)
open ck (dB dW eI)
open dV (aq dd)
open e5 (bj b9)
open eu (bb)
open cS (a3 bx eX dN)
open bP (e3 dk lV)
open b0 (kC cC)
open ea (cost)
abbrev oA (E:Type):=eu.ah E
abbrev ah (E:Type):=oA E⊕Unit
abbrev kA{E:Type}(s:bb):ah E:=.inl (.inl s)
abbrev xo{E:Type}(s:E):ah E:=.inl (.inr s)
abbrev ff{E:Type}:ah E:=.inr ()
abbrev qj (Q:Type):=eu.ak Q
inductive ak (Q:Type) where
 | ep | tj | sa | aK | o7 | tk | row (q:qj Q)
 | gs | o5 | ag deriving DecidableEq,Fintype
variable{E Q:Type}[DecidableEq E] [DecidableEq Q]
def jP (a:E):AddPorts (ah E):=
 ⟨xo a,ff,kA .tmp,by simp,by simp,by simp⟩
def sj (E:Type):AddPorts (ah E):=
 ⟨ff,kA .ao,kA .tmp,by simp,by simp,by simp⟩
def CQ:qj Q->ak Q | .ag=>.gs | q=>.row q
abbrev CR (b:Q->ay (oA E) Q) (c a:Q):=
 eu.ax E b c a id
def aj (b:E) (c:Q->ay (oA E) Q) (d a:Q):ak Q->ay (ah E) (ak Q)
 | .ep=>dB (jP b) .ep .tj
 | .tj=>dW (jP b) .tj .sa
 | .sa=>.push ff (fun _=>aL) (an .aK)
 | .aK=>.peek ff (fun _ x=>x.isSome) (.branch id (an .o7) (an .o5))
 | .o7=>dB (sj E) .o7 .tk
 | .tk=>dW (sj E) .tk (.row .aK)
 | .row q=>dd CQ (CR c d a q)
 | .gs=>.pop ff (fun _ _=>false) (.push (kA .aD) (fun _=>aL) (an .aK))
 | .o5=>a9.bR (kA .aD) .o5 .ag
 | .ag=>.halt
def aC [Fintype E] [Fintype Q] (b:E) (c:Q->ay (oA E) Q) (d a:Q):FinTM2 where
 K:=ah E
 k₀:=xo b
 k₁:=kA .aw
 Γ _:=aQ
 Λ:=ak Q
 main:=.ep
 σ:=Bool
 initialState:=false
 m:=aj b c d a
def aa (b:qZ1 E) (m r a:H) (c:H0):qZ1 (ah E):=
 aq (eu.aa m a [] 0 [] c [] b) (fun _=>af r)
variable (bD:E) (bn:Q->ay (oA E) Q) (aH ret:Q) (ai:qZ1 E)
abbrev Run (c:ak Q) (m r a:H) (b:H0) (d:ak Q) (m' r' a':H) (tab':H0) (T:H):=
 Sa (Sc (aj bD bn aH ret)) (cfg c (aa ai m r a b))
  (Y (cfg d (aa ai m' r' a' tab'))) T
def ao{n:H}(d:ai bD=af n):
  Run bD bn aH ret ai .ep 0 0 0 [] .aK 0 (n+1) 0 [] (2*n+2+1):=by
  let M := aj bD bn aH ret
  have c (v : H) : (jP bD).aq (aa ai 0 0 0 []) (af n) (af v) [] = aa ai 0 v 0 [] := by
    funext j; rcases j with (s|e)|u
    · cases s <;> rfl
    · by_cases f : e=bD
      · subst e; simpa [jP,AddPorts.aq,b3.bI,aa,aq,eu.aa] using d.symm
      · simp [jP,AddPorts.aq,b3.bI,xo,kA,ff,
          Sb,f,aa,aq,eu.aa]
    · cases u; rfl
  have h := eI M (jP bD) ak.ep ak.tj ak.sa rfl rfl (aa ai 0 0 0 []) (af n) []
  rw [Sj,show (af n).length=n by simp [af],
    show (jP bD).aq (aa ai 0 0 0 []) (af n) [] [] =aa ai 0 0 0 [] from c 0,c n] at h
  have a : Sb (aa ai 0 n 0 []) ff (aL::af n)=aa ai 0 (n+1) 0 [] := by
    funext j; rcases j with j|j; rfl; cases j; rfl
  exact bj (⟨⟨_,h⟩,le_rfl⟩ : Run bD bn aH ret ai .ep 0 0 0 [] .sa 0 n 0 [] (2*n+2))
    (⟨⟨1,congrArg (fun b => Y (cfg (ak.aK (Q:=Q)) b)) a⟩,le_rfl⟩ :
      Run bD bn aH ret ai .sa 0 n 0 [] .aK 0 (n+1) 0 [] 1)
def IV (m r:H) (a:H0):
 Run bD bn aH ret ai .aK m (r+1) 0 a .o7 m (r+1) 0 a 1:=⟨⟨1,rfl⟩,le_rfl⟩
def GD (m r:H) (a:H0):
  Run bD bn aH ret ai .o7 m r 0 a (.row .aK) m r r a (2*r+2):=by
 have b (v:H):(sj E).aq (aa ai m r 0 a) (af r) (af v) []=aa ai m r v a:=by (funext j;rcases j with (s|e)|u<;>first | cases s<;>rfl | cases u<;>rfl | rfl)
 have h:=eI (aj bD bn aH ret) (sj E) ak.o7 ak.tk (.row .aK)
  rfl rfl (aa ai m r 0 a) (af r) []
 rw [Sj,show (af r).length=r by simp [af],
  show (sj E).aq (aa ai m r 0 a) (af r) [] []=aa ai m r 0 a from b 0,b r] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def gs (m r:H) (a:H0):
  Run bD bn aH ret ai .gs m (r+1) 0 a .aK (m+1) r 0 a 1:=by
 have c:Sb (Sb (aa ai m (r+1) 0 a) ff (af r))
   (kA .aD) (aL::af m)=aa ai (m+1) r 0 a:=by (funext j;rcases j with (s|e)|u<;>first | cases s<;>rfl | cases u<;>rfl | rfl)
 exact⟨⟨1,congrArg (fun b=>Y (cfg (ak.aK (Q:=Q)) b)) c⟩,le_rfl⟩
def b7 (m:H) (a:H0):
  Run bD bn aH ret ai .aK m 0 0 a .ag 0 0 0 a (1+(m+1)):=by
 have h:=a9.da (aj bD bn aH ret) (kA .aD) .o5 .ag rfl (aa ai m 0 0 a)
 have b:Sb (aa ai m 0 0 a) (kA .aD) []=aa ai 0 0 0 a:=by (funext j;rcases j with (s|e)|u<;>first | cases s<;>rfl | cases u<;>rfl | rfl)
 rw [b,show (aa ai m 0 0 a (kA .aD)).length=m by simp [aa,aq,eu.aa,af]] at h
 exact bj (⟨⟨1,rfl⟩,le_rfl⟩:Run bD bn aH ret ai .aK m 0 0 a .o5 m 0 0 a 1)
  (⟨⟨_,h⟩,le_rfl⟩:Run bD bn aH ret ai .o5 m 0 0 a .ag 0 0 0 a (m+1))
def bS{n:H}(A:bx n) (f:e3 n) (m a:H):a3 m:=
 if ha:a+m<=n then eX A f a m ha else Sq _
def r9{n:H}(A:bx n) (f:e3 n) (m a:H):=
 if ha:a+m<=n then cost (dN A a m ha) (bS A f m a) else 0
lemma yv{n:H}(A:bx n) (f:e3 n) (m:H) (d:m<=n):
  St (fun a:Z (n+1-m)=>bS A f m a.val)=lV A f m d (dk A f m (by omega)):=by
 apply Tm
 · simp [lV]
 intro i hi hj
 have b:i+m<=n:=by simp only [TI] at hi;omega
 have c:=bP.rJ A f (m+1) (by omega) i m b (by omega)
 simpa only [UH,bS,dif_pos b] using
  (show eX A f i m b=(lV A f m d (dk A f m (by omega)))[i] from by
   simpa only [dk,bP.dh?,dif_pos rfl,dif_pos True.intro,List.getElem?_eq_getElem hj,Option.some.injEq] using c.symm)
abbrev ox{n:H}(A:bx n) (f:e3 n) (T:H):=
 ∀ (m a:H) (ha:a+m≤n) (row:H0),
  let b:=cC (dk A f m (by omega))
  Sa (Sc bn) (cfg aH (eu.aa m a [] 0 row b [] ai))
   (Y (cfg ret (eu.aa m a (bJ.al (ch.aB (eX A f a m ha)))
    (cost (dN A a m ha) (eX A f a m ha)) row b [] ai))) T
variable (hne:aH≠ret) (lQ:bn ret=.halt)
include hne lQ in
def Ob{n:H}(A:bx n) (f:e3 n) (T:H)
  (s:ox bn aH ret ai A f T) (m:H) (k:m<=n):
  let r:=n+1-m
  let g:=cC (dk A f m (by omega))
  let o:=cC (dk A f (m+1) (by omega))
  Run bD bn aH ret ai (.row .aK) m r r g .gs m r 0 o (eu.iG n r T):=by
 let M:=CR bn aH ret
 let e:=cC (dk A f m (by omega))
 have p:eu.cI bn aH ret M id:=fun _ _=>rfl
 let d:=eu.tu (id:qj Q->qj Q) ret
 have c (a:H) (ha:a<n+1-m) (row:H0):
   Sa (Sc M)
    (cfg (.gw aH) (eu.aa m a [] 0 row e [] ai))
    (Y (cfg (.dO (.aA .aI)) (eu.aa m a
      (bJ.al (ch.aB (bS A f m a))) (r9 A f m a) row e [] ai))) T:=by
  have j:a+m<=n:=by omega
  have h:=bW.eY (Sq (oA E)) d bn M ret lQ
   (by intro q hq;simp only [d,eu.tu,if_neg hq,id_eq];rfl)
   _ _ rfl (s m a j row)
  simpa only [bW.aG,cfg,Ti,d,eu.tu,if_neg hne,if_pos rfl,
   if_true,id_eq,Function.comp_id,Equiv.refl_symm,Equiv.coe_refl,bS,r9,dif_pos j] using h
 have l (a:H) (ha:a<n+1-m):r9 A f m a<=n^2:=by
  have i:a+m<=n:=by omega
  simp only [r9,dif_pos i]
  have h:=bV.lL (dN A a m i) (bS A f m a)
  change cost _ _ <= _ at h
  calc _ <= m*m := h
     _ <= n^2 := by rw [pow_two]; gcongr
 have h := eu.Oa bn aH ret M id p e ai k (show n+1-m <= n+1 by omega)
  (bS A f m) (r9 A f m) l T c
 have b:=dV.j5 CQ (fun _:Unit=>af (n+1-m)) M (aj bD bn aH ret)
  (.ag:qj Q) rfl (by intro q hn;cases q<;>first | rfl | contradiction) _ _ rfl h
 rw [yv A f m k] at b
 exact b
def sv (n T:H):=1+(2*(n+1)+2)+eu.iG n (n+1) T+1
def vk (n T:H):=(2*n+2+1)+(n+1)*sv n T+(1+(n+1+1))
include hne lQ in
def MK{n:H}(A:bx n) (f:e3 n) (T:H) (p:ox bn aH ret ai A f T)
  (m:H) (q:m<=n+1):
  Run bD bn aH ret ai .aK 0 (n+1) 0 [] .aK m (n+1-m) 0 (cC (dk A f m q)) (m*sv n T):=by
 induction m with
 | zero=>
  exact⟨⟨0,rfl⟩,TX _⟩
 | succ m ih=>
  have g:m<=n:=by omega
  have i:=ih (by omega)
  let c:=cC (dk A f m (by omega))
  let k:=cC (dk A f (m+1) (by omega))
  have b:n+1-m=(n-m)+1:=by omega
  have h:=IV bD bn aH ret ai m (n-m) c
  rw [<-b] at h
  have o:=GD bD bn aH ret ai m (n+1-m) c
  have d:=Ob bD bn aH ret ai (hne:=hne) (lQ:=lQ) A f T p m g
  have a:=gs bD bn aH ret ai m (n-m) k
  rw [<-b] at a
  have j:=bj (bj (bj h o) d) a
  have r:eu.iG n (n+1-m) T<=eu.iG n (n+1) T:=by
   unfold eu.iG;gcongr;omega
  have l:Sa _ _ _ (sv n T):=b9 j (by unfold sv;omega)
  have e:=bj i l
  have rem':n+1-(m+1)=n-m:=by omega
  rw [rem',SF]
  exact e
include hne lQ in
def sM{n:H}(A:bx n) (f:e3 n) (T:H) (c:ox bn aH ret ai A f T)
  (b:ai bD=af n):
  Run bD bn aH ret ai .ep 0 0 0 [] .ag 0 0 0 (cC (dk A f (n+1) le_rfl)) (vk n T):=by
 have first:=ao bD bn aH ret ai b
 have a:=MK bD bn aH ret ai (hne:=hne) (lQ:=lQ) A f T c (n+1) le_rfl
 rw [Nat.sub_self] at a
 exact bj (bj first a) (b7 bD bn aH ret ai (n+1) _)
end jy
end
section
namespace jB
open Computability Turing
open a7 (aQ ay af)
open bf (cfg)
open ew (aE)
open cS (a3 bx dN)
open ea (cost)
open bX (aS)
open e5 (bj b9)
abbrev Row:=eu.bb
abbrev TS:=ew.ah
abbrev WS:=j9.ah
inductive fG where
 | aD | bm | bZ | b8 | cG | bo deriving DecidableEq
instance:Fintype fG:=
 ⟨{.aD,.bm,.bZ,.b8,.cG,.bo},by intro i;cases i<;>simp⟩
structure gV (D Q:Type) where
 ax:Q->ay (fG⊕D) Q
 aH:Q
 ag:Q
 AE:aH≠ag
 gE:ax ag=.halt
variable{D Q:Type}[DecidableEq D] [DecidableEq Q]
inductive mi (D:Type) where
 | bD | eM | bZ | b8 | ld
 | Ay (s:D) | yQ (s:TS) | x2 (s:WS)
 deriving DecidableEq,Fintype
abbrev ah (D:Type):=Row⊕mi D
def B1:WS->ah D
 | .inl .bm=>.inr .eM
 | .inl .aD=>.inr .bD
 | .inl .aO=>.inr .ld
 | .inr i=>if i=0 then .inl .ao else if i=1 then .inl .aD else .inr (.x2 (.inr i))
 | s=>.inr (.x2 s)
def Lt:ah D->WS
 | .inr .eM=>.inl .bm | .inr .bD=>.inl .aD | .inr .ld=>.inl .aO
 | .inl .ao=>.inr 0 | .inl .aD=>.inr 1 | .inr (.x2 s)=>s | _=>.inl .cV
def x1:WS ↪ ah D:=⟨B1,Tv (f:=B1) (g:=Lt) (by
 intro j;rcases j with j|j
 · cases j<;>rfl
 · fin_cases j<;>rfl)⟩
def Aw:fG⊕D->ah D
 | .inl .aD=>.inl .aD | .inl .bm=>.inr .ld
 | .inl .bZ=>.inr .bZ | .inl .b8=>.inr .b8
 | .inl .cG=>.inl .cG | .inl .bo=>.inl .bo | .inr i=>.inr (.Ay i)
def Hc:ah D->fG⊕D
 | .inl .aD=>.inl .aD | .inr .ld=>.inl .bm
 | .inr .bZ=>.inl .bZ | .inr .b8=>.inl .b8
 | .inl .cG=>.inl .cG | .inl .bo=>.inl .bo | .inr (.Ay i)=>.inr i
 | _=>.inl .aD
def mI:fG⊕D ↪ ah D:=
 ⟨Aw,Tv (f:=Aw) (g:=Hc)
  (by intro j;cases j with | inl j=>cases j<;>rfl | inr j=>rfl)⟩
def Dz:TS->ah D
 | .inl i=>if i=0 then .inl .aw else if i=4 then .inl .ao else .inr (.yQ (.inl i))
 | .inr i=>if i=0 then .inr .ld else if i=1 then .inl .aD else
  if i=2 then .inl .cG else if i=3 then .inl .bo else .inr (.yQ (.inr i))
def Pv:ah D->TS
 | .inl .aw=>.inl 0 | .inl .ao=>.inl 4 | .inr .ld=>.inr 0
 | .inl .aD=>.inr 1 | .inl .cG=>.inr 2 | .inl .bo=>.inr 3
 | .inr (.yQ s)=>s | _=>.inl 1
def oo:TS ↪ ah D:=⟨Dz,Tv (f:=Dz) (g:=Pv) (by
 intro j;rcases j with i|i<;>fin_cases i<;>rfl)⟩
abbrev WPC:=j9.ak
abbrev TPC:=kN.ak
inductive ak (Q:Type) where
 | bm (s:WPC) | cA (s:Q) | tail (s:TPC) | o1 | ag
 deriving DecidableEq,Fintype
def B2 (M:gV D Q):WPC->ak Q | .ag=>.cA M.aH | s=>.bm s
def iY (M:gV D Q) (q:Q):ak Q:=if q=M.ag then .tail .ao else .cA q
def om:TPC->ak Q | .ag=>.o1 | s=>.tail s
def aj (M:gV D Q):ak Q->ay (ah D) (ak Q)
 | .bm s=>cm.bd x1 (B2 M) (j9.ax id s)
 | .cA s=>cm.bd mI (iY M) (M.ax s)
 | .tail s=>cm.bd oo om (kN.aj s)
 | .o1=>a9.bR (.inr .ld) .o1 .ag
 | .ag=>.halt
structure j7 where
 bD:H
 Ba:H0
 bZ:H
 b8:H
 aD:H
 ao:H
 aw:H0
 row:H0
def iV{n m k:H}(A:bx n) (a t:H) (c:bP.c2) (b:H0):j7:=
 ⟨n,aS A,k,t,m,a,b0.cC c,b⟩
def f1 (d:j7) (a:H0):mi D->H0
 | .bD=>af d.bD | .eM=>d.Ba | .bZ=>af d.bZ | .b8=>af d.b8
 | .ld=>a | _=>[]
def aa (d:j7) (b c:H0) (a:H):qZ1 (ah D):=
 eu.aa d.aD d.ao c a d.row d.aw [] (f1 d b)
abbrev Run (M:gV D Q) (f:ak Q) (b:qZ1 (ah D)) (g:ak Q) (c:qZ1 (ah D)) (T:H):=
 Sa (Sc (aj M)) (cfg f b) (Y (cfg g c)) T
lemma B3 (d:j7) (a:H0) (i:WS):
  aa d a [] 0 (x1 (D:=D) i)=j9.aa d.bD d.ao d.aD d.Ba 0 0 0 0 a i:=by
 rcases i with s|i
 · cases s<;>rfl
 · fin_cases i<;>rfl
lemma DJ (d:j7) (a r:H0) (c:H) (v:H0):
  Sb (aa (D:=D) d a r c) (.inr .ld) v=aa d v r c:=by
 funext j
 rcases j with s|q
 · cases s<;>rfl
 · cases q<;>rfl
def H6 (M:gV D Q){n k m:H}(A:bx n) (a t:H) (c:a+m<=n)
  (e:bP.c2) (b:H0):
  let d:=iV (m:=m) (k:=k) A a t e b
  Run M (.bm (.aA false)) (aa d [] [] 0) (.cA M.aH) (aa d (aS (dN A a m c)) [] 0)
   (j9.dH n m):=by
 let d:=iV (m:=m) (k:=k) A a t e b
 have h:=j9.xZ A a m c []
 simp only [Sj] at h
 apply cm.run x1 (B2 M) (j9.ax id) (aj M)
  (.aA false) .ag rfl (by intro s hs;cases s<;>first | contradiction | rfl) false false
  _ _ _ _ (B3 d []) (B3 d _) ?_ h
 intro i away
 rw [<-DJ d [] [] 0 (aS (dN A a m c))]
 exact Ss (away (.inl .aO)).symm _ _
def ef{m:H}(G:bx m) (k t:H) (r:H0) (c:H):
  fG⊕D->H0
 | .inl .aD=>af m | .inl .bm=>aS G
 | .inl .bZ=>af k | .inl .b8=>af t
 | .inl .cG=>r | .inl .bo=>af c | .inr _=>[]
abbrev oC (M:gV D Q) (P:H->H->qZ6):=
 ∀{m k:H}[NeZero k] (G:bx m) (t:H),
  let r:=lD.md G k t (Sm (SS k))
  Sa (Sc M.ax) (cfg M.aH (ef G k t [] 0))
   (Y (cfg M.ag (ef G k t (aE r) (cost G r)))) ((P k t).eval m)
lemma Ax{n m k:H}(A:bx n) (a t:H) (d:a+m<=n)
  (e:bP.c2) (b r:H0) (c:H) (i:fG⊕D):
  aa (iV (m:=m) (k:=k) A a t e b) (aS (dN A a m d)) r c (mI i)
   =ef (dN A a m d) k t r c i:=by
 cases i with | inl i=>cases i<;>rfl | inr i=>rfl
private lemma ve{n m k:H}(A:bx n) (a t:H) (c:a+m<=n) (d:bP.c2)
  (b:H0) (r:a3 m) (i:TS):
  aa (iV (m:=m) (k:=k) A a t d b) (aS (dN A a m c)) (aE r) (cost (dN A a m c) r) (oo (D:=D) i)
   =kN.lI (dN A a m c) d a r i:=by
 rcases i with i|i<;>fin_cases i<;>rfl
lemma BN (d:j7) (a r s:H0) (c e:H) (j:ah D)
  (b:j≠.inl .cG) (f:j≠.inl .bo):aa d a s e j=aa d a r c j:=by
 rcases j with j|q
 · cases j<;>first | contradiction | rfl
 · rfl
private def erase (M:gV D Q) (d:j7) (a r:H0) (c:H):
  Run M .o1 (aa d a r c) .ag (aa d [] r c) (a.length+1):=by
 have h:=a9.da (aj M) (.inr .ld) .o1 .ag rfl (aa d a r c)
 rw [DJ] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def Hd (M:gV D Q){n m k:H}(A:bx n) (a t:H)
  (c:a+m<=n) (f:bP.c2) (b:H0) (r:a3 m) (T:H)
  (h:Sa (Sc M.ax) (cfg M.aH (ef (dN A a m c) k t [] 0))
   (Y (cfg M.ag (ef (dN A a m c) k t (aE r) (cost (dN A a m c) r)))) T):
  let d:=iV (m:=m) (k:=k) A a t f b
  let e:=aS (dN A a m c)
  Run M (.cA M.aH) (aa d e [] 0) (.tail .ao) (aa d e (aE r) (cost (dN A a m c) r)) T:=by
 have g:=cm.run mI (iY M) M.ax (aj M)
  M.aH M.ag M.gE (by intro q hq;simp only [iY,if_neg hq,aj])
  false false _ _ _ _ (Ax A a t c f b [] 0) (Ax A a t c f b _ _) (by
   intro j away
   exact BN _ _ _ _ _ _ j (away (.inl .cG)).symm (away (.inl .bo)).symm) h
 dsimp only
 have i:iY M M.aH=.cA M.aH:=if_neg M.AE
 have l:iY M M.ag=.tail .ao:=if_pos rfl
 rw [i,l] at g
 exact g
def Px (M:gV D Q){n m k:H}(A:bx n) (a t:H) (e:a+m<=n) (c:bP.c2)
  (b:H0) (r s:a3 m) (T:H)
  (f:kN.Run .ao (kN.lI (dN A a m e) c a r)
   .ag (kN.lI (dN A a m e) c a s) T):
  let d:=iV (m:=m) (k:=k) A a t c b
  let G:=dN A a m e
  Run M (.tail .ao) (aa d (aS G) (aE r) (cost G r)) .o1
   (aa d (aS G) (aE s) (cost G s)) T:=by
 apply cm.run oo om kN.aj (aj M) .ao .ag rfl
  (by intro j hj;cases j<;>first | contradiction | rfl) false false _ _ _ _
  (ve A a t e c b r) (ve A a t e c b s) ?_ f
 intro j away
 exact BN _ _ _ _ _ _ j (away (.inr 2)).symm (away (.inr 3)).symm
def a5 (M:gV D Q) (P:H->H->qZ6) (h:oC M P)
  {n k:H}[NeZero k] (A:bx n) (t:H):
  let f:=eL.b1 A k t (Sm (SS k))
  let i:=f1 (D:=D) ⟨n,aS A,k,t,0,0,[],[]⟩ []
  jy.ox (aj M) (.bm (.aA false)) .ag i A f
   (37*(n^2+1)^2+(P k t).eval n+100*(n+2)^5+(n^2+1)):=by
 dsimp only
 intro m a ha row
 let f:=eL.b1 A k t (Sm (SS k))
 let b:=bP.dk A f m (by omega)
 let G:=dN A a m ha
 let r:=f a m ha
 let s:=cS.eX A f a m ha
 let d:=iV (m:=m) (k:=k) A a t b row
 have g:=erase M d (aS G) (aE s) (cost G s)
 rw [bX.rN] at g
 have c:=bj (bj (bj (H6 M (k:=k) A a t ha b row)
  (Hd M A a t ha b row r _ (h G t)))
  (Px M (k:=k) A a t ha b row r s _ (kN.EY A f ha m (by omega) le_rfl))) g
 apply b9 c
 have e:m<=n:=by omega
 have o:=j9.wx (N:=n^2) e le_rfl
 have l:=bX.w8 (P k t) e
 have j:=kN.EX ha
 have p:=TE e 2
 omega
end jB
end
section
namespace sZ
open Computability Turing
open jB (fG gV oC ef)
open a7 (aQ ay)
open bf (cfg)
open ew (aE)
open cS (bx)
open ea (cost)
variable{I Q:Type}[DecidableEq I]
def key (p:fG ↪ I) (i:I):fG⊕I:=
 if i=p .aD then .inl .aD else if i=p .bm then .inl .bm else
 if i=p .bZ then .inl .bZ else if i=p .b8 then .inl .b8 else
 if i=p .cG then .inl .cG else if i=p .bo then .inl .bo else .inr i
def aM (p:fG ↪ I):I ↪ fG⊕I:=
 ⟨key p,Tv (g:=Sum.elim p id) (by
  intro i;unfold key;split_ifs<;>simp_all)⟩
lemma ME (p:fG ↪ I) (q:fG):aM p (p q)=.inl q:=by
 cases q<;>simp [aM,key,p.injective.eq_iff]
def yr (p:fG ↪ I) (ax:Q->ay I Q) (aH i0:Q)
  (hne:aH≠i0) (halt:ax i0=.halt):gV I Q where
 ax q:=cm.bd (aM p) id (ax q)
 aH:=aH
 ag:=i0
 AE:=hne
 gE:=by rw [halt];rfl
def pM{m:H}(p:fG ↪ I) (G:bx m) (k t:H) (a:H0) (c:H)
 (i:I):=ef G k t a c (aM p i)
abbrev DO (p:fG ↪ I) (a:Q->ay I Q) (c b:Q) (P:H->H->qZ6):=
 ∀{m k:H}[NeZero k] (G:bx m) (t:H),
  let r:=lD.md G k t (Sm (SS k))
  Sa (Sc a) (cfg c (pM p G k t [] 0))
   (Y (cfg b (pM p G k t (aE r) (cost G r)))) ((P k t).eval m)
def FB (p:fG ↪ I) (ax:Q->ay I Q) (aH i0:Q)
  (hne:aH≠i0) (halt:ax i0=.halt) (P:H->H->qZ6)
  (run:DO p ax aH i0 P):oC (yr p ax aH i0 hne halt) P:=by
 intro m k _ G t
 apply cm.run (aM p) id ax (yr p ax aH i0 hne halt).ax
  aH i0 halt (fun _ _=>rfl) false false _ _ _ _ (fun _=>rfl) (fun _=>rfl) ?_ (run G t)
 intro j away
 cases j with
 | inl q=>exact Ui (away (p q) (ME p q))
 | inr i=>rfl
end sZ
end
section
namespace gp
open Computability Turing
open jB (gV oC mi)
open a7 (aQ ay af)
open bf (cfg)
open cS (bx)
open bX (aS)
open b0 (cC)
variable{D Q:Type}[DecidableEq D] [DecidableEq Q]
abbrev ah (D:Type):=jy.ah (mi D)
abbrev ak (Q:Type):=jy.ak (jB.ak Q)
abbrev gD:ah D:=.inl (.inr .bD)
abbrev kp:ah D:=.inl (.inr .eM)
abbrev iR:ah D:=.inl (.inr .bZ)
abbrev j2:ah D:=.inl (.inr .b8)
abbrev kJ:ah D:=.inl (.inl .aw)
abbrev aH:jB.ak Q:=.bm (.aA false)
abbrev aj (M:gV D Q):=
 jy.aj mi.bD (jB.aj M) aH .ag
abbrev aC [Fintype D] [Fintype Q] (M:gV D Q):=
 jy.aC mi.bD (jB.aj M) aH .ag
def AS{n:H}(A:bx n) (k t:H):mi D->H0:=
 jB.f1 ⟨n,aS A,k,t,0,0,[],[]⟩ []
def aa{n:H}(A:bx n) (k t:H) (a:H0):qZ1 (ah D):=
 jy.aa (AS A k t) 0 0 0 a
lemma wt{n:H}(A:bx n) (k t:H) (a:H0) (j:ah D)
  (c:j≠gD) (g:j≠kp) (d:j≠iR)
  (f:j≠j2) (b:j≠kJ):aa A k t a j=[]:=by
 rcases j with (s|e)|u
 · cases s<;>first | contradiction | rfl
 · cases e<;>first | contradiction | rfl
 · rfl
def wB (p:qZ6) (n:H):=37*(n^2+1)^2+p.eval n+100*(n+2)^5+(n^2+1)
def bH (p:qZ6) (n:H):=jy.vk n (wB p n)
def sM (M:gV D Q) (P:H->H->qZ6) (a:oC M P)
  {n k:H}[NeZero k] (A:bx n) (t:H):
  let b:=eL.aw A k t (Sm (SS k))
  Sa (Sc (aj M)) (cfg .ep (aa A k t []))
   (Y (cfg .ag (aa A k t (cC b)))) (bH (P k t) n):=
 jy.sM mi.bD (jB.aj M) aH .ag
  (AS A k t) (hne:=by intro h;cases h) (lQ:=rfl) A _ _
  (jB.a5 M P a A t) rfl
noncomputable def dt (p:qZ6):qZ6:=
 let x:=TA (R:=H)
 let c:=37*(x^2+1)^2+p+100*(x+2)^5+(x^2+1)
 let a:=(x+1)*(c+4*x^2+4*x+11+3*(x+2)^2)+4
 (2*x+2+1)+(x+1)*(1+(2*(x+1)+2)+a+1)+(1+(x+1+1))
lemma k4 (p:qZ6) (n:H):(dt p).eval n=bH p n:=by
 simp [dt,bH,wB,jy.vk,jy.sv,
  eu.iG,eu.r0]
end gp
end
section
namespace cN
open Computability Turing
open a7 (aQ ay)
open bf (cfg)
open cS (bx)
open b0 (cC)
open jB (fG)
abbrev DS:=fI.ah
abbrev DQ:=fI.ak
def Lc:fG->DS
 | .aD=>fI.gD | .bm=>fI.kp
 | .bZ=>fI.iR | .b8=>fI.j2
 | .cG=>fI.El | .bo=>fI.wS
def zE:fG ↪ DS:=⟨Lc,by decide⟩
abbrev o6:=sZ.yr zE fI.aj
 fI.aH .ag (by decide) rfl
private lemma pM{m:H}(G:bx m) (k t:H) (r:H0) (c:H):
  sZ.pM zE G k t r c=fI.aa G t k 0 0 [] r c:=by
 funext i
 rcases i with (i|i)|i
 · cases i<;>rfl
 · rfl
 · fin_cases i<;>rfl
noncomputable def Oy:jB.oC o6 fI.dt:=by
 apply sZ.FB
 intro m k _ G t
 dsimp only
 rw [pM,pM,fI.k4]
 exact fI.px G t (Sm (SS k))
abbrev ah:=gp.ah DS
abbrev ak:=gp.ak DQ
abbrev gD:ah:=gp.gD
abbrev kp:ah:=gp.kp
abbrev iR:ah:=gp.iR
abbrev j2:ah:=gp.j2
abbrev kJ:ah:=gp.kJ
abbrev aj:=gp.aj o6
abbrev aC:=gp.aC o6
abbrev aa{n:H}(A:bx n) (k t:H) (a:H0):qZ1 ah:=
 gp.aa A k t a
abbrev aw{n k:H}[NeZero k] (A:bx n) (t:H):=
 eL.aw A k t (Sm (SS k))
noncomputable abbrev dt (k t:H):=gp.dt (fI.dt k t)
def bH (n k t:H):=jy.vk n
 (37*(n^2+1)^2+fI.bt n k t+100*(n+2)^5+(n^2+1))
lemma k4 (n k t:H):(dt k t).eval n=bH n k t:=by
 rw [gp.k4]
 simp only [gp.bH,gp.wB,
  fI.k4,bH]
noncomputable def sM{n k:H}[NeZero k] (A:bx n) (t:H):
  Sa (Sc aj) (cfg .ep (aa A k t []))
   (Y (cfg .ag (aa A k t (cC (aw (k:=k) A t))))) (bH n k t):=by
 rw [<-k4,gp.k4]
 exact gp.sM o6 fI.dt Oy A t
noncomputable def Fk{K L:Type}[DecidableEq K] (b:ah ↪ K) (a:ak->L)
  (M:L->ay K L) (d:∀ q,q≠.ag->M (a q)=cm.bd b a (aj q))
  {n k:H}[NeZero k] (A:bx n) (t:H) (x y:qZ1 K)
  (f:∀ i,x (b i)=aa A k t [] i) (e:∀ i,y (b i)=aa A k t (cC (aw (k:=k) A t)) i)
  (c:∀ j,(∀ i,b i≠j)->y j=x j):
  Sa (Sc M) (cfg (a .ep) x) (Y (cfg (a .ag) y)) (bH n k t):=
 cm.run b a aj M .ep .ag rfl d false false _ _ _ _
  f e c (sM A t)
lemma wt{n:H}(A:bx n) (k t:H) (a:H0) (j:ah)
 (c:j≠gD) (f:j≠kp) (d:j≠iR) (e:j≠j2) (b:j≠kJ):
 aa A k t a j=[]:=gp.wt _ _ _ _ _ c f d e b
end cN
end
section
namespace nn
open Computability Turing
open a7 (aQ ay)
open bf (AddPorts cfg)
abbrev iu:=d2.ah
abbrev fH:=cN.ah
abbrev gW:=dn.ah
abbrev ah:=iu⊕(fH⊕(gW⊕Unit))
abbrev vS:=d2.ak
abbrev vZ:=cN.ak
abbrev vQ:=dn.aN
local instance:DecidableEq fH:=cN.aC.kDecidableEq
local instance:Fintype fH:=cN.aC.kFin
set_option synthInstance.maxSize 4096 in
instance RQ:DecidableEq ah:=inferInstanceAs
 (DecidableEq (iu⊕(fH⊕(gW⊕Unit))))
set_option synthInstance.maxSize 4096 in
instance RS:Fintype ah:=inferInstanceAs
 (Fintype (iu⊕(fH⊕(gW⊕Unit))))
def gQ:iu ↪ ah:=⟨Sum.inl,Sum.inl_injective⟩
def iq:fH ↪ ah:=⟨fun i=>.inr (.inl i),by intro i j h;exact Sum.inl.inj (Sum.inr.inj h)⟩
def lg:gW ↪ ah:=⟨fun i=>.inr (.inr (.inl i)),by intro i j h;exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
abbrev cV:ah:=.inr (.inr (.inr ()))
abbrev L8:ah:=lg dn.Ey
inductive kd where | bD | eM | bZ | b8 | aw | i6 | pn
 deriving DecidableEq
instance:Fintype kd where
 elems:={.bD,.eM,.bZ,.b8,.aw,.i6,.pn}
 complete:=by intro x;cases x<;>simp
inductive vI where | pre (i:Z 11) | aw (i:Z 5)
 deriving DecidableEq,Fintype
inductive ak where
 | pre (q:vS) | fF (p:kd) (aR:Bool)
 | aw (q:vZ) | aO (q:vQ) | clean (i:vI) | halt
 deriving DecidableEq,Fintype
def iD (q:vS):ak:=
 if q=d2.ag then .fF .bD false else .pre q
def sL (q:vZ):ak:=if q=.ag then .fF .aw false else .aw q
def rU (q:vQ):ak:=if q=.ag then .clean (.pre 0) else .aO q
def source:kd->ah
 | .bD=>gQ (eo.gl none)
 | .eM=>gQ d2.sn
 | .bZ=>gQ (eo.acc 3)
 | .b8=>gQ (eo.acc 4)
 | .aw=>iq cN.kJ
 | .i6=>gQ eo.lk
 | .pn=>gQ (eo.gl none)
def pd:kd->ah
 | .bD=>iq cN.gD
 | .eM=>iq cN.kp
 | .bZ=>iq cN.iR
 | .b8=>iq cN.j2
 | .aw=>lg dn.kJ
 | .i6=>lg dn.xP
 | .pn=>lg dn.gD
def aM (p:kd):AddPorts ah:=
 ⟨source p,pd p,cV,by cases p<;>decide,
  by cases p<;>decide,by cases p<;>decide⟩
def cq:kd->ak
 | .bD=>.fF .eM false | .eM=>.fF .bZ false
 | .bZ=>.fF .b8 false | .b8=>.aw .ep
 | .aw=>.fF .i6 false | .i6=>.fF .pn false
 | .pn=>.aO dn.aH
def Cs (i:Z 11):iu:=oJ.dT.get i
def Dt:Z 5->fH:=
 ![cN.gD,cN.kp,cN.iR,
  cN.j2,cN.kJ]
def FQ:vI->ah | .pre i=>gQ (Cs i) | .aw i=>iq (Dt i)
def FO:vI->ak
 | .pre i=>if h:i.val+1<11 then .clean (.pre ⟨i.val+1,h⟩) else .clean (.aw 0)
 | .aw i=>if h:i.val+1<5 then .clean (.aw ⟨i.val+1,h⟩) else .halt
def aj:ak->ay ah ak
 | .pre q=>cm.bd gQ iD (d2.aj q)
 | .aw q=>cm.bd iq sL (cN.aj q)
 | .aO q=>cm.bd lg rU (dn.aj q)
 | .fF p false=>ck.dB (aM p) (.fF p false) (.fF p true)
 | .fF p true=>ck.dW (aM p) (.fF p true) (cq p)
 | .clean i=>a9.bR (FQ i) (.clean i) (FO i)
 | .halt=>.halt
abbrev aC:FinTM2 where
 K:=ah
 k₀:=gQ d2.aC.k₀
 k₁:=L8
 Γ _:=aQ
 Λ:=ak
 main:=.pre d2.aC.main
 σ:=Bool
 initialState:=false
 m:=aj
def aa (a:qZ1 iu) (d:qZ1 fH)
  (b:qZ1 gW) (c:H0):qZ1 ah
 | .inl i=>a i | .inr (.inl i)=>d i | .inr (.inr (.inl i))=>b i
 | .inr (.inr (.inr _))=>c
def PX (p:kd) (a:qZ1 ah) (b:H0):
  Sa aC.step
   (cfg (.fF p false) ((aM p).aq a b [] []))
   (Y (cfg (cq p) ((aM p).aq a b b []))) (2*b.length+2):=by
 have h:=ck.eI aj (aM p) (.fF p false) (.fF p true)
  (cq p) rfl rfl a b []
 rw [Sj] at h
 exact⟨⟨_,h⟩,le_rfl⟩
def hQ:List (ah×ak):=
 (St fun i:Z 11=>(gQ (Cs i),ak.clean (.pre i)))++
 (St fun i:Z 5=>(iq (Dt i),ak.clean (.aw i)))
lemma FW:a9.kL aj .halt hQ:=by
 repeat' constructor
end nn
end
section
namespace oM
open Turing Computability
open a7 (aQ af)
open bf (cfg)
open nn (ah iu fH gW ak kd aC aa cq source pd aM iq lg cV)
open e5 (bj b9)
open d2 (result)
open cS (bx)
open bX (aS)
open hF (dz dy)
open jv (dJ eH)
open bJ (al)
local instance:DecidableEq ah:=aC.kDecidableEq
local instance:DecidableEq fH:=cN.aC.kDecidableEq
def bZ (a b:H):=dJ (dz a) (dy b)
def b8 (a b:H):=eH (dz a) (dy b)
abbrev Run (p:ak) (x:qZ1 ah) (q:ak) (y:qZ1 ah) (T:H):=
 Sa aC.step (cfg p x) (Y (cfg q y)) T
def Ae (p:kd) (b:qZ1 ah) (w:H0)
  (g:b (source p)=w) (i:b (pd p)=[]) (f:b cV=[]):
  Run (.fF p false) b (cq p) (Sb b (pd p) w) (2*w.length+2):=by
 let z:=aM p
 have a:z.aq b w [] []=b:=by
  funext j
  by_cases s:j=z.src
  · subst j;simp [show b z.src=w from g]
  by_cases d:j=z.dst
  · subst j;simp [show b z.dst=[] from i]
  by_cases h:j=z.tmp
  · subst j;simp [show b z.tmp=[] from f]
  exact bf.lN z b _ _ _ s d h
 have e:z.aq b w w []=Sb b z.dst w:=by
  conv_rhs=>rw [<-a]
  simp
 have c:=nn.PX p b w
 change Run _ (z.aq b w [] []) _ (z.aq b w w []) _ at c
 rw [a,e] at c
 exact c
lemma MY (P:qZ1 iu) (T:qZ1 fH) (O:qZ1 gW)
  (i:fH) (w:H0):
  Sb (aa P T O []) (iq i) w=aa P (Sb T i w) O []:=by
  change Sb (aa P T O []) (.inr (.inl i)) w=aa P (Sb T i w) O []
  funext q
  rcases q with p | j | o | u
  · rfl
  · by_cases h : j=i
    · subst j; simp [aa]
    · simp [aa,Sb,h]
  · rfl
  · rfl
lemma MX (P:qZ1 iu) (T:qZ1 fH) (O:qZ1 gW)
  (i:gW) (w:H0):
  Sb (aa P T O []) (lg i) w=aa P T (Sb O i w) []:=by
  change Sb (aa P T O []) (.inr (.inr (.inl i))) w=aa P T (Sb O i w) []
  funext q
  rcases q with p | j | o | u
  · rfl
  · rfl
  · by_cases h : o=i
    · subst o; simp [aa]
    · simp [aa,Sb,h]
  · rfl
def tJ (p:kd) (i:fH) (j:pd p=iq i)
  (P:qZ1 iu) (T:qZ1 fH) (O:qZ1 gW) (w:H0)
  (b:aa P T O [] (source p)=w) (c:T i=[]):
  Run (.fF p false) (aa P T O []) (cq p) (aa P (Sb T i w) O []) (2*w.length+2):=by
 have a:=Ae p (aa P T O []) w b (by rw [j];exact c) rfl
 rw [j,MY] at a
 exact a
def wO (p:kd) (i:gW) (j:pd p=lg i)
  (P:qZ1 iu) (T:qZ1 fH) (O:qZ1 gW) (w:H0)
  (b:aa P T O [] (source p)=w) (c:O i=[]):
  Run (.fF p false) (aa P T O []) (cq p) (aa P T (Sb O i w) []) (2*w.length+2):=by
 have a:=Ae p (aa P T O []) w b (by rw [j];exact c) rfl
 rw [j,MX] at a
 exact a
lemma Pr{n:H}(A:bx n) (k t:H):
  Sb (Sb (Sb (Sb (fun _:fH=>[])
   cN.gD (af n)) cN.kp (aS A))
   cN.iR (af k)) cN.j2 (af t)=
   cN.aa A k t []:=by
 funext q
 rcases q with (s|e)|u
 · cases s<;>rfl
 · cases e<;>rfl
 · rfl
lemma L4 (n:H) (b a:H0):
  Sb (Sb (Sb (fun _:gW=>[]) dn.kJ b)
   dn.xP a) dn.gD (af n)=
   dn.rB n b a:=by
 funext q;cases q<;>rfl
def PP (a b:H) {n:H} (c:bx n):
  let P:=(result a b c).stk
  let A:=eL.gT ⟨n,c⟩
  let k:=bZ a b
  let t:=b8 a b
  Run (.fF .bD false) (aa P (fun _=>[]) (fun _=>[]) []) (.aw .ep)
   (aa P (cN.aa A k t []) (fun _=>[]) []) (2*n^2+2*n+2*k+2*t+8):=by
 let P:=(result a b c).stk
 let A:=eL.gT ⟨n,c⟩
 let k:=bZ a b
 let t:=b8 a b
 let O:=fun _:gW=>([]:H0)
 let z:=fun _:fH=>([]:H0)
 let q₁:=Sb z cN.gD (af n)
 let q₂:=Sb q₁ cN.kp (aS A)
 let q₃:=Sb q₂ cN.iR (af k)
 have s₁:=tJ .bD _ rfl P z O (af n) rfl rfl
 have s₂:=tJ .eM _ rfl P q₁ O (aS A) rfl rfl
 have s₃:=tJ .bZ _ rfl P q₂ O (af k) rfl rfl
 have s₄:=tJ .b8 _ rfl P q₃ O (af t) rfl rfl
 have d:Sb q₃ cN.j2 (af t)=cN.aa A k t []:=
  Pr A k t
 rw [d] at s₄
 apply b9 (bj (bj (bj s₁ s₂) s₃) s₄)
 simp only [af,Sn,bX.rN]
 omega
def PO (a b:H) {n:H} (d:bx n) (c:H0):
  let P:=(result a b d).stk
  let A:=eL.gT ⟨n,d⟩
  let T:=cN.aa A (bZ a b) (b8 a b) c
  let e:=al (bV.iB ⟨n,d⟩)
  Run (.fF .aw false) (aa P T (fun _=>[]) []) (.aO dn.aH)
   (aa P T (dn.rB n c e) []) (2*c.length+2*n^2+2*n+6):=by
 let P:=(result a b d).stk
 let A:=eL.gT ⟨n,d⟩
 let T:=cN.aa A (bZ a b) (b8 a b) c
 let e:=al (bV.iB ⟨n,d⟩)
 let z:=fun _:gW=>([]:H0)
 let q₁:=Sb z dn.kJ c
 let q₂:=Sb q₁ dn.xP e
 have s₁:=wO .aw _ rfl P T z c rfl rfl
 have s₂:=wO .i6 _ rfl P T q₁ e rfl rfl
 have s₃:=wO .pn _ rfl P T q₂ (af n) rfl rfl
 have f:Sb q₂ dn.gD (af n)=
   dn.rB n c e:=L4 n c e
 rw [f] at s₃
 apply b9 (bj (bj s₁ s₂) s₃)
 have g:e.length<=n^2:=b0.eC (bV.jS ⟨n,d⟩)
 simp only [af,Sn]
 omega
end oM
end
section
namespace nm
open Computability Turing
open a7 (aQ af)
open bf (cfg)
open nn
open d2 (result)
open oJ (dT bD rW)
open a9 (ba g0 Cp)
open cS (bx)
def yP:List fH:=[cN.gD,cN.kp,
 cN.iR,cN.j2,cN.kJ]
lemma dm:hQ.map Tf=dT.map gQ++yP.map iq:=rfl
lemma Lx{p:iu}(a:p∈dT):gQ p∈hQ.map Tf:=by
 rw [dm]
 exact List.mem_append_left _ (List.mem_map.mpr ⟨p,a,rfl⟩)
lemma Ly{p:fH}(a:p∈yP):iq p∈hQ.map Tf:=by
 rw [dm]
 exact List.mem_append_right _ (List.mem_map.mpr ⟨p,a,rfl⟩)
lemma Cf (j:gW⊕Unit):(Tg (Tg j):ah)∉hQ.map Tf:=by
 rw [dm]
 intro h
 rcases List.mem_append.mp h with h|h<;>obtain⟨i,_,eq⟩:=List.mem_map.mp h<;>cases eq
def aW{n:H}(a b:H) (c A:bx n) (k t:H) (d e:H0):=
 aa (result a b c).stk (cN.aa A k t d) (dn.x7 e) []
lemma FU{n:H}(a b:H) (c A:bx n) (k t:H) (d e:H0):
  (⟨none,false,g0 hQ (aW a b c A k t d e)⟩:aC.Cfg)=haltList aC e:=by
  congr 1
  funext j
  rw [a9.oW]
  rcases j with p|p
  · split
    · rfl
    · rename_i h
      exact oJ.Mc a b c p (fun hp => h (Lx hp))
  rcases p with p|p
  · split
    · rfl
    · rename_i h
      apply cN.wt A k t d p <;> intro f <;> subst p <;>
        exact h (Ly (by simp [yP]))
  rcases p with p|u
  · rw [if_neg (Cf (.inl p))]
    cases p <;> rfl
  · cases u
    rw [if_neg (Cf (.inr ()))]
    rfl
lemma EW{K L:Type}(b:List (K×L)) (a:qZ1 K):
  a9.bH b a=
   ((b.map Tf).map fun i=>(a i).length).sum+b.length:=by
 induction b with
 | nil=>rfl
 | cons p cB ih=>
  change (a p.1).length+1+a9.bH cB a=_
  simp only [ih,SG,Tr,Sl]
  omega
def jr{n:H}(a b:H) (c:bx n) (k t:H) (d:H0):=
 bD (result a b c).stk+n+n^2+k+t+d.length+17
lemma wy{n:H}(a b:H) (c A:bx n) (k t:H) (d f:H0):
  a9.bH hQ (aW a b c A k t d f)+1=jr a b c k t d:=by
 rw [EW,dm,TO,Vm]
 have e:((dT.map gQ).map (fun j=>(aW a b c A k t d f j).length)).sum=
   bD (result a b c).stk:=by rw [Td];rfl
 rw [e]
 change _+((af n).length+((bX.aS A).length+
  ((af k).length+((af t).length+(d.length+0)))))+16+1=_
 simp only [af,Sn,bX.rN,jr]
 omega
def kU{n:H}(a b:H) (c A:bx n) (k t:H) (d e:H0):
  Sa aC.step (cfg (.clean (.pre 0)) (aW a b c A k t d e))
   (Y (haltList aC e)) (jr a b c k t d):=by
 have h:=Cp aj .halt hQ FW rfl (aW a b c A k t d e)
 rw [wy,FU] at h
 exact h
def bF (n a b k t c:H):=4*n^2+2*n+rW a b+n+n^2+k+t+c+17
lemma PI{n:H}(a b:H) (c:bx n) (k t:H) (d:H0):
  jr a b c k t d<=bF n a b k t d.length:=by
 have h:=oJ.OV a b c
 unfold jr bF
 omega
end nm
end
section
namespace s0
open Computability Turing
open a7 (aQ)
open bf (cfg)
open nn
open d2 (result)
open oM (bZ b8)
open cS (bx)
open b0 (cC)
lemma eA (s:H0):initList aC s=
  cfg (iD d2.aC.main)
   (aa (initList d2.aC s).stk (fun _=>[]) (fun _=>[]) []):=by
 classical
  change (⟨Y aC.main,false,(initList aC s).stk⟩ : aC.Cfg)=
    ⟨Y aC.main,false,aa (initList d2.aC s).stk (fun _=>[]) (fun _=>[]) []⟩
  congr 1
  funext j
  rcases j with p | p | p | u
  · by_cases h : p=eo.nY
    · subst p
      simp [initList,aa,aC,gQ,d2.aC]
      rfl
    · simp [initList,aa,aC,gQ,d2.aC,h]
  · rfl
  · rfl
  · rfl
noncomputable def MM (a b:H){n:H}(c:bx n):
  Sa aC.step (initList aC (bX.aE a b c))
   (Y (cfg (.fF .bD false) (aa (result a b c).stk (fun _=>[]) (fun _=>[]) [])))
   (d2.gR a b c):=by
 have d (q:vS) (hq:q≠d2.ag):
   aj (iD q)=cm.bd gQ iD (d2.aj q):=by
  simp only [iD,if_neg hq,aj]
 have h:=cm.run gQ iD d2.aj aj
  d2.aC.main d2.ag rfl d false false
  (initList d2.aC (bX.aE a b c)).stk (result a b c).stk
  (aa (initList d2.aC (bX.aE a b c)).stk (fun _=>[]) (fun _=>[]) [])
  (aa (result a b c).stk (fun _=>[]) (fun _=>[]) []) (fun _=>rfl) (fun _=>rfl)
  (by intro j hj;rcases j with p|p|p|u;exact Ui (hj p rfl);rfl;rfl;rfl)
  (d2.sy a b c)
 rw [eA]
 exact h
noncomputable def Ps{n k:H}[NeZero k] (A:bx n) (t:H) (P:qZ1 iu):
  Sa aC.step
   (cfg (.aw .ep) (aa P (cN.aa A k t []) (fun _=>[]) []))
   (Y (cfg (.fF .aw false)
    (aa P (cN.aa A k t (cC (cN.aw (k:=k) A t))) (fun _=>[]) [])))
   (cN.bH n k t):=by
 have a (q:vZ) (hq:q≠.ag):
   aj (sL q)=cm.bd iq sL (cN.aj q):=by
  simp only [sL,if_neg hq,aj]
 exact cN.Fk iq sL aj a A t _ _
  (fun _=>rfl) (fun _=>rfl)
  (by intro j hj;rcases j with p|p|p|u;rfl;exact Ui (hj p rfl);rfl;rfl)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments in
def L9 (a:Tolerance) (g:Input) (P:qZ1 iu) (T:qZ1 fH):
  let b:=cC (eL.qT a.val.num.natAbs a.val.den g)
  let e:=bJ.al (bV.iB g)
  let d:=(eL.mX a g).flatMap encodeNatural
  Sa aC.step
   (cfg (.aO dn.aH) (aa P T (dn.rB g.1 b e) []))
   (Y (cfg (.clean (.pre 0)) (aa P T (dn.x7 d) [])))
   (dn.mN g.1):=by
 have c (q:vQ) (hq:q≠.ag):
   aj (rU q)=cm.bd lg rU (dn.aj q):=by
  simp only [rU,if_neg hq,aj]
 exact cm.run lg rU dn.aj aj
  dn.aH .ag rfl c false false _ _ _ _ (fun _=>rfl) (fun _=>rfl)
  (by intro j hj;rcases j with p|p|p|u;rfl;rfl;exact Ui (hj p rfl);rfl)
  (zA.Gn a g)
end s0
end
section
namespace zz
open Computability Turing
open a7 (aQ)
open nn (aC aa)
open oM (bZ b8)
open e5 (bj b9)
open b0 (cC)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
def gR (a b:H) (g:Input):=
 let n:=g.1
 let k:=bZ a b
 let t:=b8 a b
 let c:=cC (eL.qT a b g)
 d2.gR a b g.2+(2*n^2+2*n+2*k+2*t+8)+
  cN.bH n k t+(2*c.length+2*n^2+2*n+6)+
  dn.mN n+nm.jr a b g.2 k t c
noncomputable def run (c:Tolerance) (g:Input):
  TM2OutputsInTime aC (encodeInput c g)
   (Y ((eL.mX c g).flatMap encodeNatural))
   (gR c.val.num.natAbs c.val.den g):=by
 let a:=c.val.num.natAbs
 let b:=c.val.den
 let k:=bZ a b
 let t:=b8 a b
 let A:=eL.gT g
 let P:=(d2.result a b g.2).stk
 let d:=cC (eL.qT a b g)
 let T:=cN.aa A k t d
 let e:=(eL.mX c g).flatMap encodeNatural
 letI:NeZero k:=⟨by simp [k,bZ,jv.dJ]⟩
 have s₁:=s0.MM a b g.2
 have s₂:=oM.PP a b g.2
 have s₃:=s0.Ps (k:=k) A t P
 have s₄:=oM.PO a b g.2 d
 have s₅:=s0.L9 c g P T
 have s₆:=nm.kU a b g.2 A k t d e
 exact bj (bj (bj (bj (bj s₁ s₂) s₃) s₄) s₅) s₆
end zz
end
section
namespace zy
open Computability Turing
open a7 (aQ)
open nn (aC aa)
open oM (bZ b8)
open e5 (bj b9)
open b0 (cC)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open zz (gR run)
set_option synthInstance.maxSize 4096 in
def rf (n a b:H):=
 let k:=bZ a b
 let t:=b8 a b
 (2*n^2+2*n+2*k+2*t+8)+(2*(n+2)^4+2*n^2+2*n+6)+
  dn.mN n+nm.bF n a b k t ((n+2)^4)
set_option synthInstance.maxSize 4096 in
noncomputable def tV (a b:H):qZ6:=
 let x:=TA (R:=H)
 dn.dt+9*x^2+7*x+3*(x+2)^4+
  SW (oJ.rW a b+3*bZ a b+3*b8 a b+31)
set_option synthInstance.maxSize 4096 in
lemma HV (a b n:H):(tV a b).eval n=rf n a b:=by
 simp only [tV,Tc,TF,Uv,Polynomial.eval_ofNat,
  TR,TQ,dn.k4]
 unfold rf nm.bF
 ring
set_option synthInstance.maxSize 4096 in
noncomputable def dt (a b:H):qZ6:=
 d2.dt a b+cN.dt (bZ a b) (b8 a b)+
  tV a b
set_option synthInstance.maxSize 4096 in
lemma lG (a b:H) (g:Input):
  gR a b g<=(dt a b).eval (bX.aE a b g.2).length:=by
 let n:=g.1
 let k:=bZ a b
 let t:=b8 a b
 let N:=(bX.aE a b g.2).length
 let c:=cC (eL.qT a b g)
 have h:c.length<=(n+2)^4:=b0.A6 _ _
 have e:=nm.PI a b g.2 k t c
 have l:gR a b g<=d2.gR a b g.2+
   cN.bH n k t+rf n a b:=by
  unfold gR rf nm.bF at*
  dsimp only [n,k,t,c] at*
  omega
 have f:n<=N:=bX.y2 a b g.2
 have d:=d2.lG a b g.2
 have j:cN.bH n k t<=(cN.dt k t).eval N:=by
  rw [<-cN.k4]
  exact bX.w8 _ f
 have i:rf n a b<=(tV a b).eval N:=by
  rw [<-HV]
  exact bX.w8 _ f
 unfold dt
 simp only [Tc]
 exact l.trans (SJ (SJ d j) i)
set_option synthInstance.maxSize 4096 in
noncomputable def L3 (a:Tolerance) (g:Input):
  TM2OutputsInTime aC (encodeInput a g)
   (Y ((eL.mX a g).flatMap encodeNatural))
   ((dt a.val.num.natAbs a.val.den).eval (encodeInput a g).length):=
 b9 (run a g) (lG a.val.num.natAbs a.val.den g)
set_option synthInstance.maxSize 4096 in
def Gr:TM2ComputableAux Γ' Γ':=⟨aC,Sq _,Sq _⟩
set_option synthInstance.maxSize 4096 in
lemma solution:
  ∃ (aC:Turing.TM2ComputableAux Tw Tw)
   (oR:Tolerance->Input->qZ5),
   ∀ ε:Tolerance,∃ bF:qZ6,
    ∀ aY:Input,
     let b:=encodeInput ε aY
     let a:=(oR ε aY).flatMap encodeNatural
     Nonempty (Turing.TM2OutputsInTime aC.tm
      (b.map aC.inputAlphabet.symm) (Y (a.map aC.outputAlphabet.symm))
      (bF.eval b.length))∧
     (IsTournament aY->
      ∃ cZ:qZ3 aY.1,
       oR ε aY=St (fun v:Z aY.1=>(cZ v).val)∧
        ∀ optimumCandidate:qZ3 aY.1,
         (cost aY.2 cZ:ℚ)<=(1+ε.val)*cost aY.2 optimumCandidate):=by
  refine ⟨Gr,eL.mX,fun ε => ⟨dt ε.val.num.natAbs ε.val.den,fun g => ?_⟩⟩
  constructor
  · change Nonempty (TM2OutputsInTime aC ((encodeInput ε g).map id)
      (Y (((eL.mX ε g).flatMap encodeNatural).map id)) _)
    simpa only [List.map_id] using Nonempty.intro (L3 ε g)
  · exact eL.L2 ε g
end zy
end
theorem OMA.solution:type_of%@OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.main:=zy.solution

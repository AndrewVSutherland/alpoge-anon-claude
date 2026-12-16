import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

namespace FrequentlyNhdsWithinIffAddEqZeroTheory

open MvPolynomial MaxSynthPendingDepthDifferentiableTheory Filter Topology

noncomputable section

variable {ι : Type}

structure submoduleCompletion (V : ℕ → Submodule ℝ (submoduleInProof_4 ι)) : Prop where
  one : ∀ d, (1 : submoduleInProof_4 ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : submoduleInProof_4 ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (submoduleInProof_4 ι)}

theorem submoduleCompletion.const (hV : submoduleCompletion V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def InlPolynomialCondition (V : ℕ → Submodule ℝ (submoduleInProof_4 ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem InlPolynomialCondition.const (hV : submoduleCompletion V) (d : ℕ) (c : ℂ) : InlPolynomialCondition V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem InlPolynomialCondition.mono (hV : submoduleCompletion V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) : InlPolynomialCondition V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem InlPolynomialCondition.constGt_4 (hV : submoduleCompletion V) {d : ℕ} {f : submoduleInProof_4 ι} (hf : f ∈ V d) : InlPolynomialCondition V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem InlPolynomialCondition.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) (hG : InlPolynomialCondition V d G) :
    InlPolynomialCondition V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem InlPolynomialCondition.intermediateFieldGt {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) (hG : InlPolynomialCondition V d G) :
    InlPolynomialCondition V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem InlPolynomialCondition.mul (hV : submoduleCompletion V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) (hG : InlPolynomialCondition V e G) :
    InlPolynomialCondition V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem InlPolynomialCondition.mprInProof {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, InlPolynomialCondition V d (F a)) :
    InlPolynomialCondition V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem InlPolynomialCondition.inlMemInr (hV : submoduleCompletion V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, InlPolynomialCondition V (dg a) (F a)) : InlPolynomialCondition V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using InlPolynomialCondition.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact InlPolynomialCondition.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem InlPolynomialCondition.pow (hV : submoduleCompletion V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) (m : ℕ) :
    InlPolynomialCondition V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using InlPolynomialCondition.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact InlPolynomialCondition.mul hV ih hF

theorem InlPolynomialCondition.detIdentity (hV : submoduleCompletion V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : InlPolynomialCondition V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem InlPolynomialCondition.eval (hV : submoduleCompletion V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (hJImpl : ∀ k, InlPolynomialCondition V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    InlPolynomialCondition V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine InlPolynomialCondition.mprInProof _ _ fun m hm => ?_
  have h1 : InlPolynomialCondition V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    InlPolynomialCondition.mul hV (InlPolynomialCondition.const hV 0 _) (InlPolynomialCondition.inlMemInr hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => InlPolynomialCondition.pow hV (hJImpl i) (m i)))
  refine InlPolynomialCondition.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def piecewiseInProof {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def subgroupNormSq {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ subgroupInProof_8, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (piecewiseInProof a z e i)

theorem subgroupMemAdd (hV : submoduleCompletion V) {n δ : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ subgroupInProof_8, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (hJImpl : ∀ k, InlPolynomialCondition V 4 (fun x => J x k)) (hZImpl : ∀ k, InlPolynomialCondition V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => subgroupNormSq subgroupInProof_8 a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ subgroupInProof_8, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (InlPolynomialCondition.detIdentity hV (InlPolynomialCondition.eval hV J hJImpl G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (piecewiseInProof a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, InlPolynomialCondition V 1 (fun x => (E x i r s : ℂ)) := fun r s => InlPolynomialCondition.constGt_4 hV (hE i r s)
    have t1 : InlPolynomialCondition V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      InlPolynomialCondition.mono hV (by norm_num) (InlPolynomialCondition.add (InlPolynomialCondition.mul hV (c 0 0) (hZImpl (a i))) (InlPolynomialCondition.mono hV (by norm_num) (c 0 1)))
    have t2 : InlPolynomialCondition V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      InlPolynomialCondition.mul hV (hZImpl i) (InlPolynomialCondition.add (InlPolynomialCondition.mul hV (c 1 0) (hZImpl (a i))) (InlPolynomialCondition.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (InlPolynomialCondition.detIdentity hV (InlPolynomialCondition.intermediateFieldGt t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [subgroupNormSq, Finset.sum_apply]


def submoduleSubmodule_2 (ι : Type) (d : ℕ) : Submodule ℝ (submoduleInProof_4 ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem submoduleSubmodule_2.grImpl : submoduleCompletion (submoduleSubmodule_2 ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coord_mem [Fintype ι] [DecidableEq ι] (L : List (submoduleInProof_4 ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.grImpl [Fintype ι] [DecidableEq ι] (al : CharZeroFamCondition) (L : List (submoduleInProof_4 ι)) : submoduleCompletion (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : submoduleInProof_4 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem tailIdentity : ∀ k x : ℕ, ModularRelationBounds.iteratedTower k x = MaxSynthPendingDepthDifferentiableTheory.iteratedTower k x
  | 0, x => rfl
  | k + 1, x => by simp only [ModularRelationBounds.iteratedTower, MaxSynthPendingDepthDifferentiableTheory.iteratedTower, tailIdentity k x]

abbrev toLexInProof (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : toLexInProof n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : toLexInProof n := Sum.inr (i, 1)

def submoduleRatFunc (n : ℕ) : Finset (toLexInProof n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def zzImpl {n : ℕ} (x : toLexInProof n → ℝ) : Fin n → ℂ := fun i => ModularRelationBounds.K.finSumFinEquivInProof c₁ c₂ x i

def EEImpl {n : ℕ} (x : toLexInProof n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def equivFinInProof {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : submoduleInProof_4 (toLexInProof n) :=
  fun x => subgroupNormSq subgroupInProof_8 a (UnlikelyIntersections.ballInProof (zzImpl x)) (zzImpl x) (EEImpl x)

def mvPolynomialEqAeval {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : toLexInProof n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem injectiveElim_5 (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem inlMembership_4 {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : toLexInProof n) ∈ submoduleRatFunc n := by simp [submoduleRatFunc]

theorem inrNotMem {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : toLexInProof n) ∉ submoduleRatFunc n := by simp [submoduleRatFunc]

theorem cardLeMul_6 (n : ℕ) : (submoduleRatFunc n).card = 4 * n := by
  rw [submoduleRatFunc, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem cardEqMul_5 (n : ℕ) : Fintype.card (toLexInProof n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem piecewiseEq {n : ℕ} {x y : toLexInProof n → ℝ} (h : ∀ i, i ∉ submoduleRatFunc n → x i = y i) : zzImpl x = zzImpl y := by
  funext k
  simp only [zzImpl, ModularRelationBounds.K.finSumFinEquivInProof]
  rw [h (c₁ k) (inrNotMem (k, 0)), h (c₂ k) (inrNotMem (k, 1))]

theorem piecewiseIdentity_2 {n : ℕ} (x p : toLexInProof n → ℝ) : zzImpl ((submoduleRatFunc n).piecewise x p) = zzImpl p :=
  piecewiseEq fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem piecewiseIdentity_3 {n : ℕ} (x p : toLexInProof n → ℝ) : EEImpl ((submoduleRatFunc n).piecewise x p) = EEImpl x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (inlMembership_4 _)

theorem sqrtIdentity_5 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    zzImpl (mvPolynomialEqAeval G w) = fun i => ModularRelationBounds.K.sqrtInProof_5 (w i).1 (w i).2 := by
  funext i
  simp [zzImpl, ModularRelationBounds.K.finSumFinEquivInProof, mvPolynomialEqAeval, c₁, c₂]

theorem sqrtStrictBound_2 (gcdCondition_10 : ModularRelationBounds.K.GcdCondition_2) (t u : ℝ) : |(ModularRelationBounds.K.sqrtInProof_5 t u).re| < 1 ∧ 3 / 4 < (ModularRelationBounds.K.sqrtInProof_5 t u).im := by
  have h : ModularRelationBounds.K.sqrtInProof_5 t u ∈ Set.range (fun p : ℝ × ℝ => ModularRelationBounds.K.sqrtInProof_5 p.1 p.2) := ⟨(t, u), rfl⟩
  rw [gcdCondition_10.2.2.2] at h
  exact h

theorem discriminantIdentity_2 {w : ℂ} (hw : 0 < w.im) : UnlikelyIntersections.upperHalfPlaneOfComplex w = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex w := by
  rw [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos hw, JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem uniformBounds_81 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem inlMembershipInjEqNe (gcdCondition_10 : ModularRelationBounds.K.GcdCondition_2) {n : ℕ} {x y : toLexInProof n → ℝ} {i : toLexInProof n} (hi : i ∉ submoduleRatFunc n) (h : x i ≠ y i) :
    zzImpl x ≠ zzImpl y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (inlMembership_4 e)
  · have hk := congrFun he k
    simp only [zzImpl, ModularRelationBounds.K.finSumFinEquivInProof] at hk
    have := @gcdCondition_10.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem subgroupIff_8 {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    subgroupNormSq subgroupInProof_8 a j z e = 0 ↔ (∀ G ∈ subgroupInProof_8, MvPolynomial.eval j G = 0) ∧ ∀ i, piecewiseInProof a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ subgroupInProof_8, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (piecewiseInProof a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [subgroupNormSq, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem polynomialEqEvalEval (ValuationMatrixCondition : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (ValuationMatrixCondition.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((ValuationMatrixCondition.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem polynomialIdentity_219 (ValuationMatrixCondition : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (ValuationMatrixCondition.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (ValuationMatrixCondition.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem subgroupSubgroupEquiv_4 {n : ℕ} (gcdCondition_10 : ModularRelationBounds.K.GcdCondition_2) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (subgroupEquiv_3 : Finset (Fin n)) (q : toLexInProof n → ℝ)
    (hdetImpl : ∀ i, 0 < EEImpl q i 0 0 * EEImpl q i 1 1 - EEImpl q i 0 1 * EEImpl q i 1 0)
    (hCm : ∀ i ∈ subgroupEquiv_3, EEImpl q i 1 0 ≠ 0) (hw : ¬ PolynomialEvalRingHomCondition (equivFinInProof subgroupInProof_8 a) (submoduleRatFunc n) q) : PolynomialSubgroupCondition subgroupInProof_8 a subgroupEquiv_3 (zzImpl q) := by
  simp only [PolynomialEvalRingHomCondition, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have logHeightLeFinrank : ∀ᶠ x in 𝓝 q, ∀ i, 0 < EEImpl x i 0 0 * EEImpl x i 1 1 - EEImpl x i 0 1 * EEImpl x i 1 0 ∧
      (i ∈ subgroupEquiv_3 → EEImpl x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : toLexInProof n → ℝ => EEImpl x i 0 0 * EEImpl x i 1 1 - EEImpl x i 0 1 * EEImpl x i 1 0 := by
      simp only [EEImpl]; fun_prop
    have hc2Impl : Continuous fun x : toLexInProof n → ℝ => EEImpl x i 1 0 := by
      simp only [EEImpl]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (hdetImpl i)).and ?_
    by_cases hi : i ∈ subgroupEquiv_3
    · exact (hc2Impl.continuousAt.eventually_ne (hCm i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (zzImpl : (toLexInProof n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := gcdCondition_10.2.1
    have h2 : Continuous fun x : toLexInProof n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto zzImpl (𝓝[{x | zzImpl x ≠ zzImpl q}] q) (𝓝[≠] zzImpl q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually logHeightLeFinrank).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨hG0Impl, hR0Impl⟩ := (subgroupIff_8 subgroupInProof_8 a _ _ _).mp hg0
  refine ⟨⟨fun G hG => hG0Impl G hG, fun i => Matrix.of fun r s => ((EEImpl x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    inlMembershipInjEqNe gcdCondition_10 hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((EEImpl x k r s : ℝ) : ℂ)).det =
        ((EEImpl x k 0 0 * EEImpl x k 1 1 - EEImpl x k 0 1 * EEImpl x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := hR0Impl k
    simp only [piecewiseInProof, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (inlMembership_4 _)
    refine ⟨?_, ?_⟩
    · rw [polynomialIdentity_219]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, EEImpl]
      rw [polynomialEqEvalEval, h2, Complex.ofReal_zero]

theorem subgroupSubgroupEquiv_2 (al : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition) (gcdCondition_10 : ModularRelationBounds.K.GcdCondition_2) (padicIntDistinct : SubmoduleCardCondition_6) : submoduleBinaryPolynomial := by
  intro n₀ h hh n hn δ subgroupInProof_8 a subgroupEquiv_3 T subringMvPolynomial hMvPolynomialEqZero hT hAddIdentity_10 hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := gcdCondition_10.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have hLogEqBy_28 : 16 ≤ S := by omega
  have hCardIdentity_140 : Fintype.card (toLexInProof n) ≤ S := by rw [cardEqMul_5]; omega
  obtain ⟨L, hok, hL⟩ := hK (toLexInProof n) (Fin n) c₁ c₂ S (injectiveElim_5 n) hLogEqBy_28 hCardIdentity_140
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ subringMvPolynomial →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ UnlikelyIntersections.SubgroupDetCondition subgroupInProof_8 a subgroupEquiv_3 g z) := by
    intro z
    by_cases hz : z ∈ subringMvPolynomial
    · obtain ⟨g, hg⟩ := hAddIdentity_10 z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose idealIdentity hgm using hg
  have hc : ∀ w : ℂ, ∃ submoduleInProof_36 : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → ModularRelationBounds.K.sqrtInProof_5 submoduleInProof_36.1 submoduleInProof_36.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => ModularRelationBounds.K.sqrtInProof_5 p.1 p.2) := by rw [gcdCondition_10.2.2.2]; exact hw
      obtain ⟨submoduleInProof_36, htu⟩ := hr
      exact ⟨submoduleInProof_36, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose zeroLocusGt hcz using hc
  have hzzImpl : ∀ z ∈ subringMvPolynomial, zzImpl (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i)) = z := by
    intro z hz
    rw [sqrtIdentity_5]
    funext i
    have hb := (hgm z hz).2.2 i
    have powBoundCastInjective := uniformBounds_81 hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) powBoundCastInjective.1 powBoundCastInjective.2
  set P : Finset (toLexInProof n → ℝ) := subringMvPolynomial.image fun z => mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i) with hPdef
  have hinj : Set.InjOn (fun z => mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i)) subringMvPolynomial := by
    intro z hz z' hz' he
    have := congrArg zzImpl he
    simp only at this
    rw [hzzImpl z hz, hzzImpl z' hz'] at this
    exact this
  have hP : P.card = subringMvPolynomial.card := Finset.card_image_of_injOn hinj
  have hgW : equivFinInProof subgroupInProof_8 a ∈ W L ^ S := by
    have hV := W.grImpl al L
    have hJImpl : ∀ k, InlPolynomialCondition (fun d => W L ^ d) 4 (fun x => UnlikelyIntersections.ballInProof (zzImpl x) k) := fun k => by
      have e : (fun x => UnlikelyIntersections.ballInProof (zzImpl x) k) = fun x => JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (ModularRelationBounds.K.finSumFinEquivInProof c₁ c₂ x k) :=
        funext fun x => discriminantIdentity_2 (w := zzImpl x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (sqrtStrictBound_2 gcdCondition_10 (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have hZImpl : ∀ k, InlPolynomialCondition (fun d => W L ^ d) 1 (fun x => zzImpl x k) := fun k =>
      ⟨by show (fun x => (zzImpl x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (zzImpl x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => EEImpl x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => EEImpl x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coord_mem L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (subgroupMemAdd hV subgroupInProof_8 a hMvPolynomialEqZero (fun x => UnlikelyIntersections.ballInProof (zzImpl x)) zzImpl EEImpl hJImpl hZImpl hE)
  have aevalEqEvalEval : ∀ p : toLexInProof n → ℝ, ∃ F : MvPolynomial (toLexInProof n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = equivFinInProof subgroupInProof_8 a ((submoduleRatFunc n).piecewise x p) := by
    intro p
    have hV := submoduleSubmodule_2.grImpl (ι := toLexInProof n)
    have hJImpl : ∀ k, InlPolynomialCondition (submoduleSubmodule_2 (toLexInProof n)) 4 (fun x => UnlikelyIntersections.ballInProof (zzImpl ((submoduleRatFunc n).piecewise x p)) k) := fun k => by
      simp only [piecewiseIdentity_2]
      exact InlPolynomialCondition.const hV 4 _
    have hZImpl : ∀ k, InlPolynomialCondition (submoduleSubmodule_2 (toLexInProof n)) 1 (fun x => zzImpl ((submoduleRatFunc n).piecewise x p) k) := fun k => by
      simp only [piecewiseIdentity_2]
      exact InlPolynomialCondition.const hV 1 _
    have hE : ∀ i r s, (fun x => EEImpl ((submoduleRatFunc n).piecewise x p) i r s) ∈ submoduleSubmodule_2 (toLexInProof n) 1 := fun i r s => by
      simp only [piecewiseIdentity_3]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [EEImpl]⟩
    obtain ⟨F, hF, hF'⟩ := subgroupMemAdd hV subgroupInProof_8 a hMvPolynomialEqZero _ _ _ hJImpl hZImpl hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have hstrictPullback : CardSubMembershipCondition K S L (equivFinInProof subgroupInProof_8 a) (submoduleRatFunc n) T P := by
    refine ⟨hok, hgW, hT, aevalEqEvalEval, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hz1Impl := hzzImpl z hz
    refine ⟨?_, ?_, ?_⟩
    · show subgroupNormSq subgroupInProof_8 a _ _ _ = 0
      rw [subgroupIff_8, hz1Impl]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [piecewiseInProof, EEImpl, mvPolynomialEqAeval, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < EEImpl ((submoduleRatFunc n).piecewise (mvPolynomialEqAeval (idealIdentity z') fun i => zeroLocusGt (z' i)) (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i))) i 0 0 *
            EEImpl ((submoduleRatFunc n).piecewise (mvPolynomialEqAeval (idealIdentity z') fun i => zeroLocusGt (z' i)) (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i))) i 1 1 -
            EEImpl ((submoduleRatFunc n).piecewise (mvPolynomialEqAeval (idealIdentity z') fun i => zeroLocusGt (z' i)) (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i))) i 0 1 *
            EEImpl ((submoduleRatFunc n).piecewise (mvPolynomialEqAeval (idealIdentity z') fun i => zeroLocusGt (z' i)) (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i))) i 1 0 := by
          intro i
          rw [piecewiseIdentity_3]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ subgroupEquiv_3, EEImpl ((submoduleRatFunc n).piecewise (mvPolynomialEqAeval (idealIdentity z') fun i => zeroLocusGt (z' i)) (mvPolynomialEqAeval (idealIdentity z) fun i => zeroLocusGt (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [piecewiseIdentity_3]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := subgroupSubgroupEquiv_4 gcdCondition_10 subgroupInProof_8 a subgroupEquiv_3 _ hd hc hw
        rwa [piecewiseIdentity_2, hz1Impl] at this
      · have e : z = z' := hz1Impl.symm.trans ((piecewiseEq hoff).trans (hzzImpl z' hz'))
        subst e
        rfl
  have hcnt := padicIntDistinct 8 K (toLexInProof n) S L (equivFinInProof subgroupInProof_8 a) (submoduleRatFunc n) T P hstrictPullback
  rw [hP, cardLeMul_6] at hcnt
  have hLogEqBy_54 : MaxSynthPendingDepthDifferentiableTheory.iteratedTower (4 * n + 8 + 11) S ≤ isUnitIffEval n₀ h δ := by
    have e : isUnitIffEval n₀ h δ = MaxSynthPendingDepthDifferentiableTheory.iteratedTower (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [isUnitIffEval, tailIdentity]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have htwImpl : ((MaxSynthPendingDepthDifferentiableTheory.iteratedTower (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((isUnitIffEval n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr hLogEqBy_54
  have hPowEqPolynomial : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h0Impl : (0 : ℝ) ≤ ((isUnitIffEval n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul htwImpl hPowEqPolynomial h0 h0Impl
  exact absurd (lt_of_le_of_lt (le_trans hcnt hm) hcard) (lt_irrefl _)
end

end FrequentlyNhdsWithinIffAddEqZeroTheory

theorem subgroupSubgroupEquiv_2 (al : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition) (gcdCondition_10 : ModularRelationBounds.K.GcdCondition_2) (padicIntDistinct : SubmoduleCardCondition_6) : submoduleBinaryPolynomial := FrequentlyNhdsWithinIffAddEqZeroTheory.subgroupSubgroupEquiv_2 al gcdCondition_10 padicIntDistinct

end ModularOptimalSubvarieties

import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.SpanBoundIndex
import P.SiegelModularVarieties.UniformOptimalBounds.AMemAlgebraicClosure

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.hImageDisjoint
open SiegelModularVarieties Matrix MvPolynomial hAddIdentity_13
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem evalIff {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem mvPolynomialIdentity_35 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem computableGtSub {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem dimBound (f : subgroupRingAut) (lv : subringInProof g M) {W : Set (Pt g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : MvPolynomialEvalCondition_10 K M w ω W) : zilberPinkConjectureEqToL M W ≤ w := by
  have minpolyIdentity := f.coeffX_7 g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (minpolyIdentity.ne τ (computableGtSub hW.1 hτ))
  have e : zilberPinkConjectureEqToL M W = _ := (f.coeffX_2 _ _ _ _ _ minpolyIdentity).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.submoduleMatrix_25 _ _ (((f.coeffX_3 _ _ _ _ _ minpolyIdentity).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [mvPolynomialIdentity_35, ← evalIff hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have LatticeSubmoduleCondition := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.existsDifferentiableOnMetric, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (spanBound M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [LatticeSubmoduleCondition, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem renameMemRangeCast {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ rangeCast) (m) :
    (rename c P).coeff m ∈ rangeCast := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem valuationEqOne_6 {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem isHomogeneousEqEval_3 (detEqFromCols : IdealInjectiveCondition) {P : MvPolynomial (toLexInProof (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → Pt g}
    (h : ∀ i, τ i ∈ pNeEval g) (i : Fin j) : ∃ Q : MvPolynomial (toLexInProof g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ pNeEval g, eval (spanBound M x) Q = eval (spanBound M (fromBlocksIdentity (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, spanBound M (τ l) (c ∘ Sum.map (idealInProof l) (idealInProof l))) *
    X (c ∘ Sum.map (idealInProof i) (idealInProof i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [mvPolynomialIdentity_35]
  congr 2
  funext c
  rw [((detEqFromCols g j).1 _ (valuationEqOne_6 h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (Pt g)} (hV : Sub M V) {P Q : MvPolynomial (toLexInProof g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : Pt g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (spanBound M a) P ≠ 0)
    (rNeEval : eval (spanBound M b) Q ≠ 0) : ∃ x ∈ V, eval (spanBound M x) P ≠ 0 ∧ eval (spanBound M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (toLexInProof g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      ClosedImpl (univSubgroup M) {τ ∈ pNeEval g | eval (spanBound M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (spanBound M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (spanBound M x) P = 0
    · exact Or.inl ⟨computableGtSub hV.1 hx, e⟩
    · exact Or.inr ⟨computableGtSub hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, rNeEval (h hb).2]

def subgroupInProof_19 (V : Set (Pt g)) (P : MvPolynomial (toLexInProof (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → Pt g, (∀ i, τ i ∈ V) ∧ eval (spanBound M (fromBlocksIdentity τ)) P ≠ 0

theorem subgroupInProof_19.mul (detEqFromCols : IdealInjectiveCondition) {V : Set (Pt g)} (hV : Sub M V) {P Q : MvPolynomial (toLexInProof (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : subgroupInProof_19 V P) (q : subgroupInProof_19 V Q) : subgroupInProof_19 V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Pt g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (spanBound M (fromBlocksIdentity a)) P ≠ 0 ∧ eval (spanBound M (fromBlocksIdentity b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1Impl, b2Impl⟩ := q
      exact ⟨a, b, a1, b1Impl, a2, b2Impl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, b1Impl, a2, b2Impl, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := isHomogeneousEqEval_3 detEqFromCols hP (fun i => computableGtSub hV.1 (a1 i)) i
      obtain ⟨Q', q1Impl, q2Impl⟩ := isHomogeneousEqEval_3 detEqFromCols hQ (fun i => computableGtSub hV.1 (b1Impl i)) i
      obtain ⟨x, hx, x1, x2Impl⟩ := both hV p1 q1Impl (a1 i) (b1Impl i)
        (by rwa [p2 _ (computableGtSub hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [q2Impl _ (computableGtSub hV.1 (b1Impl i)), Function.update_eq_self])
      refine ⟨_, _, valuationEqOne_6 a1 i hx, valuationEqOne_6 b1Impl i hx, p2 x (computableGtSub hV.1 hx) ▸ x1, q2Impl x (computableGtSub hV.1 hx) ▸ x2Impl, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, b2Impl, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 b2Impl⟩

theorem cIdentity_15 (detEqFromCols : IdealInjectiveCondition) {V : Set (Pt g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (Pt (j * g))))
    (h : ∀ W ∈ t, ∃ P, SubfieldWittVectorCondition Set.univ D P ∧ subgroupInProof_19 V P ∧ ∀ T ∈ W, eval (spanBound M T) P = 0) :
    ∃ (Θ : MvPolynomial (toLexInProof (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ subgroupInProof_19 V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (spanBound M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, a4Impl⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, b1Impl, b2Impl⟩, -⟩, b3Impl, b4Impl⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul b2Impl,
      a3.mul detEqFromCols hV a2 b2Impl b3Impl, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [b4Impl T hT, mul_zero]
    · rw [a4Impl W' m T hT, zero_mul]

theorem isHomogeneousEqZero (detEqFromCols : IdealInjectiveCondition) {V : Set (Pt g)} (hV : Sub M V) {Θ : MvPolynomial (toLexInProof (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : subgroupInProof_19 V Θ) (z : ∀ W : Fin j → Set (Pt g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      differentiableOnGtEval M (W i) < differentiableOnGtEval M V) → ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ W i) → eval (spanBound M (fromBlocksIdentity τ)) Θ = 0) : MvPolynomialUnivCondition_2 M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → Pt g, (∀ i, a i ∈ V) ∧ eval (spanBound M (fromBlocksIdentity a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ differentiableOnGtEval M W < differentiableOnGtEval M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q1Impl, q2Impl⟩ := isHomogeneousEqEval_3 detEqFromCols hΘ (fun i => computableGtSub hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, q1Impl⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [q2Impl _ (computableGtSub hV.1 (a1 i)), Function.update_eq_self]⟩, fun W w1Impl w2Impl submoduleExpSym x hx => by_contra fun x0 =>
          hc ⟨_, valuationEqOne_6 a1 i (w2Impl hx), q2Impl x (computableGtSub hV.1 (w2Impl hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨w1Impl, w2Impl, submoduleExpSym⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W w1Impl w2Impl using fun i => e i (Finset.mem_univ i)
  exact a2 (z W w1Impl a w2Impl)

theorem existsSSupMemDim (f : subgroupRingAut) (lv : subringInProof g M) {Z P : Set (Pt g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → zilberPinkConjectureEqToL M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, NcardUnivCondition M Z W ∧ P ⊆ W ∧ differentiableOnGtEval M W ≤ differentiableOnGtEval M P := by
  have n1 := (f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ (f.coeffX_7 g M _ lv.1)).1).2.2.2.2
  have valuationLePow : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ differentiableOnGtEval M W ≤ differentiableOnGtEval M P) ∧ zilberPinkConjectureEqToL M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) valuationLePow
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : zilberPinkConjectureEqToL M W < zilberPinkConjectureEqToL M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup valuationLePow ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem subIdentity_264 (f : subgroupRingAut) (lv : subringInProof g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Pt g} (hp : p ∈ pNeEval g) :
    Sub M (F.detLog (pNeEval g) (spanBound M) K p) ∧ F.detLog (pNeEval g) (spanBound M) K p ⊆ lieMvPolynomial M p ∧
      ∀ W, p ∈ W → W ⊆ F.detLog (pNeEval g) (spanBound M) K p → differentiableOnGtEval M W = sd p - zilberPinkConjectureEqToL M W := by
  have minpolyIdentity := f.coeffX_7 g M _ lv.1
  have sp := f.coeffX_12 g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.subIff_5 _ _ _ _ _ _ _ _ _ minpolyIdentity sp).2.1 K hK p hp
  refine ⟨((f.binaryPolynomial _ _ _ _ _ minpolyIdentity).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.coeffX_9 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem subBound_76 (f : subgroupRingAut) (lv : subringInProof g M) {W : Set (Pt g)} (hW : Sub M W) {p : Pt g} (hp : p ∈ W) :
    (sd p : ℤ) - zilberPinkConjectureEqToL M W ≤ differentiableOnGtEval M W := by
  have minpolyIdentity := f.coeffX_7 g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.coeffX_9 g M _ lv.1).2.2 p (computableGtSub hW.1 hp)
  obtain ⟨S, s1, s2, s3Impl⟩ := Nat.sInf_mem (s := {n | ∃ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ W ⊆ S ∧ dim (univSubgroup M) S = n})
    ⟨_, _, (f.coeffX_12 g M _ lv.1 lv.2).top, computableGtSub hW.1, rfl⟩
  have : zilberPinkConjectureEqToL M (lieMvPolynomial M p) ≤ zilberPinkConjectureEqToL M S := (f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ minpolyIdentity).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [differentiableOnGtEval, polynomialMvPolynomial_2, ← s3Impl, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem evalEqUniv (f : subgroupRingAut) (alg : LieSubmoduleSubmoduleCondition_6) (lv : subringInProof g M) {V : Set (Pt g)} {𝔩 : Lie g} {τ₀ q : Pt g} (n : SubSubmoduleCondition 𝔩 τ₀)
    (hV : V ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ₀)) (hq : q ∈ submoduleSubmodule 𝔩 τ₀) :
    differentiableOnGtEval M V + zilberPinkConjectureEqToL M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (subDep q) q) ≤ sd q + minpolyIdentity 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.coeffX_10 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, b1Impl, b2Impl, -, b3Impl⟩ := (f.coeffX_8 g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.coeffX_8 g q).2.1 𝔥 b1Impl
  rw [a2, c2] at b2Impl
  have := Nat.sInf_le (s := {n | ∃ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ V ⊆ S ∧ dim (univSubgroup M) S = n})
    ⟨_, ((f.coeffX_9 g M _ lv.1).1 _).2 ⟨𝔥, q, b1Impl, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, b2Impl v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [differentiableOnGtEval, polynomialMvPolynomial_2, sub_add_cancel]
  omega

theorem lowGen (f : subgroupRingAut) (alg : LieSubmoduleSubmoduleCondition_6) : HImageDisjointSubfieldCondition := by
  intro detEqFromCols up low gen cut g j M μ δ ω R V lv natAbsInProof_2 hR hM hω hj hV mvPolynomialLeFinrank deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := subalgebraInProof_13.countableSubfield ∅
    exact ⟨_, subalgebraInProof_13.countableAlgebraicClosure (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      subalgebraInProof_13.isAlgClosedAlgebraicClosure _⟩
  have sV := computableGtSub hV.1
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = {T ∈ pNeEval (j * g) | ∀ P ∈ {P : MvPolynomial (toLexInProof (j * g) M) ℂ | SubfieldWittVectorCondition rangeCast δ P ∧
    ∀ T ∈ fromBlocksIdentity '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V}, eval (spanBound M T) P = 0}, eval (spanBound M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := mvPolynomialLeFinrank Z ⟨_, fun P h => h.1, hZImpl⟩
  have derivationInProof_3 : ∀ W, Sub M W → W ⊆ Z → zilberPinkConjectureEqToL M W ≤ μ + j * zilberPinkConjectureEqToL M V := fun W a b => dimBound f natAbsInProof_2 a (K := rangeCast) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, n2Impl⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, n2Impl⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (hZImpl.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), n2Impl.rename_isHomogeneous⟩, renameMemRangeCast c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, SubSubmoduleCondition 𝔩 τ ∧ V ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ) ∧ minpolyIdentity 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.coeffX_8 g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.coeffX_8 g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (arithmeticActionEqLinearMap f.coeffX y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, algebraMapIdentity_6⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv natAbsInProof_2 K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun lieInProof_138 τ a b => Nat.find_min' ex ⟨lieInProof_138, τ, a, b, rfl⟩)
    fun τ h => (subIdentity_264 f natAbsInProof_2 K2 ((detEqFromCols g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← algebraMapIdentity_6] at lo
  obtain ⟨Θ, k, t1, t2, t3Impl, univPiFinset⟩ := cIdentity_15 detEqFromCols hV (E 1 R) (oneMemPow.toFinset.filter fun W => fromBlocksIdentity p₀ ∉ W) fun W m => by
    obtain ⟨m1, prodEqMul⟩ := Finset.mem_filter.1 m
    have maxLeMaxRightMap := oneMemPow.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W natAbsInProof_2 hR hM hω maxLeMaxRightMap.1 (oneBound W maxLeMaxRightMap)
    by_contra hc
    refine prodEqMul (c2.superset ⟨((detEqFromCols g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine isHomogeneousEqZero detEqFromCols hV (t1.trans ?_) t2 t3Impl fun W hW τ hτ => ?_
  · have : (oneMemPow.toFinset.filter fun W => fromBlocksIdentity p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ oneMemPow ▸ powBoundInProof).trans hω)
    exact polynomialIdentity_2 (k := 1) hR ((Le.mul (Le.subInProof_2 (cardLeMinpoly 1 this)) (Le.subInProof_2 le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv natAbsInProof_2 K1 K2 fun i => (hW i).1
  have pV := fun i => (hW i).2.1 (h1 i).1
  have bp := ((detEqFromCols g j).1 p fun i => sV (pV i)).1
  obtain ⟨d1, -, d2⟩ := subIdentity_264 f natAbsInProof_2 K2 bp
  obtain ⟨W', w1Impl, w2Impl, submoduleExpSym⟩ := existsSSupMemDim f natAbsInProof_2 derivationInProof_3 d1 fun T hT => hZImpl.superset ⟨hT.1, fun P ⟨⟨⟨n, _, n2Impl⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, n2Impl, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, pV, rfl⟩)⟩
  refine univPiFinset W' (Finset.mem_filter.2 ⟨oneMemPow.mem_toFinset.2 w1Impl, fun m => ?_⟩) _ (w2Impl (h2 τ hτ))
  choose γ _ q q1Impl q2Impl using fun i => hl (pV i)
  obtain ⟨γ', hγ⟩ := (detEqFromCols g j).2.2 γ
  have e1 : sd (fromBlocksIdentity p) = sd (fromBlocksIdentity q) := by
    rw [funext q2Impl, ← hγ q fun i => (q1Impl i).1]
    exact arithmeticActionIdentity_38 f.coeffX f.coeffX_6 γ' ((detEqFromCols g j).1 q fun i => (q1Impl i).1).1
  have u := up g j 𝔩 τ₀ q n q1Impl
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (subDep (q i)) (q i)) + (zilberPinkConjectureEqToL M V + 1)) ≤
      ∑ i, (zilberPinkConjectureEqToL M (W i) + minpolyIdentity 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := evalEqUniv f alg lv n hl (q1Impl i)
    have b := (subIdentity_264 f lv K2 (sV (pV i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [q2Impl i]; exact arithmeticActionIdentity_38 f.coeffX f.coeffX_6 _ (q1Impl i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := subBound_76 f natAbsInProof_2 w1Impl.1 m
  have b := derivationInProof_3 W' w1Impl.1 w1Impl.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end SiegelOptimalBounds.U.hImageDisjoint

import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.ContDiffConstImCLM

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory

open Metric Set Module FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory OfIsUnitDetFinrankEqOneIffTheory CompContDiffOnImCLMTheory MaxSynthPendingDepthDifferentiableTheory

theorem smoothGtCard {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : HasDerivAtCondition X} {b : ℕ → ℕ} (hC : SmoothImpl C) (h : NormedAddCommGroupNormedSpace_4 C b) (g : I → X → ℝ) (hg : ∀ i, addSubmonoidInProof C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    SmoothImpl ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      NormedAddCommGroupNormedSpace_4 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, SmoothImpl ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (contDiffOnInProof_2 hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact memUnivInl (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := detLogGtAdd (hS T) (polynomialLePow (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine smoothInProof_3 (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (memUnivInl ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def idealInProof_7 (L : List (submoduleInProof_4 ι)) : HasDerivAtCondition (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem submoduleMembership_186 (L : List (submoduleInProof_4 ι)) : (1 : submoduleInProof_4 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem monotoneInProof_12 (L : List (submoduleInProof_4 ι)) {d e : ℕ} (h : d ≤ e) {f : submoduleInProof_4 ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (submoduleMembership_186 L)

theorem fMemPow {L : List (submoduleInProof_4 ι)} {d : ℕ} {f : submoduleInProof_4 ι} (h : addSubmonoidInProof (idealInProof_7 L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact monotoneInProof_12 L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem addSubmonoidIdeal {L : List (submoduleInProof_4 ι)} (d : ℕ) : ∀ f ∈ W L ^ d, addSubmonoidInProof (idealInProof_7 L) d f := by
  have h1 : ∀ f ∈ W L, addSubmonoidInProof (idealInProof_7 L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact addSubmonoidGtMul a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem ltTransMem {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : finSumFinEquivInProof e₁ e₂ x n ∈ JInvariantUnlikelyIntersections.HsInProof :=
  lt_trans (by norm_num) (sqrtStrictBound_2 _ _).2

def SubalgebraCondition_5 {ν : Type} (e₁ e₂ : ν → ι) (L : List (submoduleInProof_4 ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ subalgebraInProof_2, φ = fun x => h (finSumFinEquivInProof e₁ e₂ x n)

theorem updateEqAdd_2 {ν : Type} {e₁ e₂ : ν → ι} {L : List (submoduleInProof_4 ι)} (hL : SubalgebraCondition_5 e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : addSubmonoidInProof oneBound_21 d f) : addSubmonoidInProof (idealInProof_7 L) d (fun x => f (finSumFinEquivInProof e₁ e₂ x n)) :=
  addSubmonoidGt (C := oneBound_21) (D := idealInProof_7 L) (fun x => finSumFinEquivInProof e₁ e₂ x n) (fun x _ => ltTransMem e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiffGt_6 {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => finSumFinEquivInProof e₁ e₂ x n) :=
  (contDiffGtSqrt k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem smImpl (j0Impl : J0Impl) {ν : Type} {e₁ e₂ : ν → ι} {L : List (submoduleInProof_4 ι)} (hL : SubalgebraCondition_5 e₁ e₂ L) {φ : submoduleInProof_4 ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (contDiffOnInProof_4 j0Impl hh k).comp_contDiff (contDiffGt_6 e₁ e₂ n k) fun x => ltTransMem e₁ e₂ x n

theorem mvPolynomialMemP (j0Impl : J0Impl) {ν : Type} {e₁ e₂ : ν → ι} {L : List (submoduleInProof_4 ι)} (hL : SubalgebraCondition_5 e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : SubringPullCondition_3 S L := by
  intro φ hφ
  refine ⟨smImpl j0Impl hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have q1Impl : addSubmonoidInProof oneBound_21 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    addSubmonoidGtAdd (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine monotoneInProof_12 L (d := 8) (by omega) (fMemPow (.congr (fun x _ => ?_) (updateEqAdd_2 hL n (.add
    (addSubmonoidGtMul (.mul (.mul (.mul q1Impl q1Impl) succIdentity_5) (addSubmonoidGtFderiv_2 j0Impl hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (addSubmonoidGtMul (.mono (by omega) (.mul (.mul (.mul addSubmonoidGtSub addSubmonoidGtSub) addSubmonoidOneBound) (addSubmonoidGtFderiv_2 j0Impl hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((sqrtIdentity_11 (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((sqrtIdentity_10 (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => finSumFinEquivInProof e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have mulLePow := ((((contDiffOnInProof_4 j0Impl hh 1).differentiableOn (by simp)).differentiableAt
    (isOpenInProof_2.mem_nhds (ltTransMem e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => finSumFinEquivInProof e₁ e₂ x n) x _ = _
  rw [mulLePow]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (finSumFinEquivInProof e₁ e₂ x n).re = sqrtInProof_3 (x (e₁ n)) := sqrtIdentity_8 _ _
  have r2 : (finSumFinEquivInProof e₁ e₂ x n).im - 3 / 4 = sqrtInProof_4 (x (e₂ n)) := by rw [finSumFinEquivInProof, sqrtIdentity_12]; ring
  simp only [affineHeightEqLogHeight, evalIdentity_22, r1, r2]
  ring

theorem tailIdentity (k x : ℕ) : MaxSynthPendingDepthDifferentiableTheory.iteratedTower k x = ModularRelationBounds.iteratedTower k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ModularRelationBounds.addEqPow, ← ih]; rfl

theorem logLeFinrank (j0Impl : J0Impl) (hJImpl : ContDiffOnCondition_2) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (submoduleInProof_4 ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : SubalgebraCondition_5 e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : NormedAddCommGroupNormedSpace_2 (idealInProof_7 L) S (ModularRelationBounds.iteratedTower 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have a4Impl : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have ackBound_2 : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← a4Impl]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ submoduleFrame, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (contDiffOnInProof_3 N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (contDiffOnInProof_3 N).G := fun m f hf =>
    ⟨⟨m, f, submoduleFrameIff.1 hf, Or.inl rfl⟩, ⟨m, f, submoduleFrameIff.1 hf, Or.inr rfl⟩⟩
  have hJSubsetIci : SmoothImpl (contDiffOnInProof_3 N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (contDiffOnInProof_3 N).U :=
        (contDiffOnInProof_5 j0Impl (submoduleFrameIff.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have mvPolynomialInProof_22 : ∀ m, addSubmonoidInProof (contDiffOnInProof_3 N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (submoduleFrameIff.2 (Or.inl rfl))).1
  have mulIdentity_23 : ∀ m, addSubmonoidInProof (contDiffOnInProof_3 N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (submoduleFrameIff.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : addSubmonoidInProof (contDiffOnInProof_3 N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := smoothGtCard hJSubsetIci (hJImpl N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (addSubmonoidGtAdd c1 (.mul (mvPolynomialInProof_22 m) (mvPolynomialInProof_22 m)) (-1))
      · exact .mono (by omega) (mulIdentity_23 m)
      · exact .add c1 (.mul (mvPolynomialInProof_22 m) (mvPolynomialInProof_22 m))
      · exact .add c1 (.mul (mulIdentity_23 m) (mulIdentity_23 m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set C2Impl : HasDerivAtCondition (Fin N → ℂ) := ⟨(contDiffOnInProof_3 N).U, (contDiffOnInProof_3 N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have primrecGtUnpair : ∀ {d f}, addSubmonoidInProof (contDiffOnInProof_3 N) d f → addSubmonoidInProof C2Impl d f := fun h =>
    polynomialLePow (C := contDiffOnInProof_3 N) (C' := C2Impl) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, addSubmonoidInProof C2Impl 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => finSumFinEquivInProof e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (C2Impl.ext (κ → ℝ)).U := fun x => ⟨fun m => sqrtStrictBound_2 _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = finSumFinEquivInProof e₁ e₂ x n := fun x n => by simp [φ]
  have hcoImpl : ∀ i, ∃ f, addSubmonoidInProof (C2Impl.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, addSubmonoidGt_2 (.mul (primrecGtUnpair (mvPolynomialInProof_22 (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, finSumFinEquivInProof, sqrtIdentity_8]; exact (sqrtIdentity_11 _).2.1
      · refine ⟨_, addSubmonoidGt_2 (.mono (by omega) (addSubmonoidGtAdd (primrecGtUnpair (mulIdentity_23 (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, finSumFinEquivInProof, sqrtIdentity_12, add_sub_cancel_left]; exact (sqrtIdentity_10 _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using hcoImpl
  have hHasDerivAtEqDifferentiableAt : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (contDiffGt_6 e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z hZImpl
  refine (hFMulIdentity (C := C2Impl.ext (κ → ℝ)) (D := idealInProof_7 L) φ 2 S _ (smoothInProof hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨hHasDerivAtEqDifferentiableAt x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z hZImpl).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((differentiableAtInProof_2 (smoothInProof hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (hHasDerivAtEqDifferentiableAt x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), addSubmonoidGt_2 (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases subalgebraIff_6.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), primrecGtUnpair (.gen (hgen _ q hq).1), primrecGtUnpair (.gen (hgen _ q hq).2)]
  · show ModularRelationBounds.iteratedTower 6 _ ≤ _
    rw [show ModularRelationBounds.iteratedTower 8 S = ModularRelationBounds.iteratedTower 6 (ModularRelationBounds.iteratedTower 1 (ModularRelationBounds.iteratedTower 1 S)) by rw [addIdentity_19, addIdentity_19]]
    have hB : ContainsSpecialLinearImpl (ModularRelationBounds.iteratedTower 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine succPowLePowRightLe 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ ModularRelationBounds.iteratedTower 1 S := xBound 1 S
    have a2 : 65536 ≤ ModularRelationBounds.iteratedTower 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, depEqZero]
    nlinarith

end ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory

namespace ModularRelationBounds.K

open Set FderivProdMkDivImTheory OfIsUnitDetFinrankEqOneIffTheory SqLtOneIffAbsLtOneCompContDiffOnTheory MaxSynthPendingDepthDifferentiableTheory

theorem cardInjective (j0Impl : J0Impl) (hJImpl : ContDiffOnCondition_2) : GcdCondition_2 := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ SubalgebraCondition_5 e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (contDiffGtSqrt 0).continuous,
    fun p q h => ?_, rangeIdentity_153⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, hasFDerivAtApply, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, mvPolynomialMemP j0Impl hL h1, fun S' h => ⟨by omega, by omega, ν, hasFDerivAtApply, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [tailIdentity]
      have hS : SmoothImpl (idealInProof_7 L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (smImpl j0Impl hL hg 1).contDiffOn]⟩
      refine logLeFinrank j0Impl hJImpl he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (coeffIdentity_14 Finset.univ fun i => addSubmonoidGtMul (addSubmonoidIdeal S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => differentiableAtInProof_2 hS (addSubmonoidIdeal S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ hasFDerivAtApply e₁ e₂ S he h1 h2
    have hL : SubalgebraCondition_5 e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        subalgebraInProof_2.map fun h x => h (finSumFinEquivInProof e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, hasFDerivAtApply, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (addSubmonoidIff _ _).1 (oneBound_142 (submoduleFrameIff.2 (Or.inl rfl)))
    obtain ⟨b1Impl, b2Impl⟩ := (addSubmonoidIff _ _).1 (oneBound_208 j0Impl)
    have c1 := fMemPow (updateEqAdd_2 hL n a1)
    have c2 := fMemPow (updateEqAdd_2 hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, fMemPow (updateEqAdd_2 hL n b1Impl), fMemPow (updateEqAdd_2 hL n b2Impl)⟩
  · have a1 : sqrtInProof_3 p.1 = sqrtInProof_3 q.1 := by rw [← sqrtIdentity_8 p.1 p.2, ← sqrtIdentity_8 q.1 q.2]; exact congrArg _ h
    have a2 : sqrtInProof_4 p.2 = sqrtInProof_4 q.2 := by
      have := congrArg Complex.im h
      simp only [sqrtIdentity_12] at this
      linarith
    exact Prod.ext ((sqrtIdentity_11 p.1).2.1.trans    (by rw [a1]; exact (sqrtIdentity_11 q.1).2.1.symm))
      ((sqrtIdentity_10 p.2).2.1.trans (by rw          [a2]; exact (sqrtIdentity_10 q.2).2.1.symm))

end ModularRelationBounds.K

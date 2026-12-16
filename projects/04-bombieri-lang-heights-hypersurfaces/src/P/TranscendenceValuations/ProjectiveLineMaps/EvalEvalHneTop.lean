import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialIdeal
import P.TranscendenceValuations.ProjectiveLineMaps.DegreeLTEvalEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial Height

namespace C.SiegelImpl

variable {L : Type} [Field L]

open Classical in
noncomputable def rankIdentity {κ : Type} (S : Finset κ) (c : S → L) : κ → L :=
  fun j => if h : j ∈ S then c ⟨j, h⟩ else 0

theorem rankIdentityIdentity {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) (r : κ → L) :
    r ⬝ᵥ rankIdentity S c = (fun j : S => r j) ⬝ᵥ c := by
  classical
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [rankIdentity, hj]),
    ← Finset.sum_attach S, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [rankIdentity, j.2]

theorem logHeightIdentity_33 [NumberField L] {κ : Type} [Fintype κ] (S : Finset κ) (c : S → L) :
    logHeight (rankIdentity S c) = logHeight c := by
  classical
  have h : rankIdentity S c ∘ Equiv.sumCompl (fun j => j ∈ S) = Sum.elim c (0 : {j // ¬ j ∈ S} → L) := by
    funext x
    cases x with
    | inl j => simp [rankIdentity, j.2]
    | inr j => simp [rankIdentity, j.2]
  rw [← logHeight_comp_equiv (Equiv.sumCompl (fun j => j ∈ S)) (rankIdentity S c), h,
    logHeight_sumElim_zero_eq]

theorem logHeightNonpos [NumberField L] {ι : Type} [Finite ι] (x : ι → L)
    (hx : ∀ i, x i = 0 ∨ x i = -1 ∨ x i = 1) : logHeight x ≤ 0 := by
  classical
  let y : Fin 3 → L := ![0, -1, 1]
  let g : ι → Fin 3 := fun i => if x i = 0 then 0 else if x i = -1 then 1 else 2
  have hxy : x = y ∘ g := by
    funext i
    simp only [Function.comp_apply, g, y]
    rcases hx i with h | h | h <;> split_ifs <;> simp_all
  rw [hxy]
  refine (logHeight_comp_le g y).trans (le_of_eq ?_)
  show logHeight (Matrix.vecCons 0 ![-1, 1]) = 0
  rw [logHeight_cons_zero, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]

end C.SiegelImpl

theorem logHeightDistinct {L : Type} [Field L] [NumberField L] {ι κ : Type} [Fintype κ]
    (R : ι → κ → L) (J : ℝ) (hJImpl : 0 ≤ J) (hR : ∀ i, logHeight (R i) ≤ J)
    (hkerImpl : ∃ v : κ → L, v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v : κ → L, v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧
      logHeight v ≤ (Fintype.card κ : ℝ) * J +
        (Module.finrank ℚ L : ℝ) * Real.log ((Fintype.card κ).factorial : ℝ) := by
  classical
  let supp : (κ → L) → Finset κ := fun w => Finset.univ.filter (fun j => w j ≠ 0)
  have hP : ∃ n, ∃ w : κ → L, w ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ (supp w).card = n := by
    obtain ⟨w, hw, hwk⟩ := hkerImpl
    exact ⟨_, w, hw, hwk, rfl⟩
  obtain ⟨v, hvImpl, zMod_270, hvs⟩ := Nat.find_spec hP
  have hminImpl : ∀ w : κ → L, w ≠ 0 → (∀ i, R i ⬝ᵥ w = 0) → (supp v).card ≤ (supp w).card := by
    intro w hw hwk
    rw [hvs]
    exact Nat.find_min' hP ⟨w, hw, hwk, rfl⟩
  set S := supp v with hS
  have hmemS : ∀ j, j ∈ S ↔ v j ≠ 0 := fun j => by simp [hS, supp]
  obtain ⟨j0Impl, hj0⟩ : ∃ j0Impl, v j0Impl ≠ 0 := by
    by_contra h
    push Not at h
    exact hvImpl (funext h)
  have hUnivEqMemErase : j0Impl ∈ S := (hmemS j0Impl).mpr hj0
  have hLogBound_36 : ∀ w : κ → L, (∀ i, R i ⬝ᵥ w = 0) → (∀ j, j ∉ S → w j = 0) →
      w = (w j0Impl / v j0Impl) • v := by
    intro w hwk hwS
    by_contra hNeInProof
    have hu : w - (w j0Impl / v j0Impl) • v ≠ 0 := sub_ne_zero.mpr hNeInProof
    have hNIdentity_2 : ∀ i, R i ⬝ᵥ (w - (w j0Impl / v j0Impl) • v) = 0 := by
      intro i
      rw [dotProduct_sub, dotProduct_smul, hwk i, zMod_270 i, smul_zero, sub_zero]
    have h1 := hminImpl _ hu hNIdentity_2
    have h2 : supp (w - (w j0Impl / v j0Impl) • v) ⊆ S.erase j0Impl := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        rw [div_mul_cancel₀ _ hj0, sub_self]
      · by_contra hjSImpl
        apply hj
        have hvj : v j = 0 := by
          by_contra h'
          exact hjSImpl ((hmemS j).mpr h')
        rw [hwS j hjSImpl, hvj, mul_zero, sub_zero]
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem hUnivEqMemErase] at h3
    have h4 := Finset.card_pos.mpr ⟨j0Impl, hUnivEqMemErase⟩
    omega
  let B : ι → (S → L) := fun i j => R i j
  let vS : S → L := fun j => v j
  have hSiegelIdentity_9 : C.SiegelImpl.rankIdentity S vS = v := by
    funext j
    by_cases h : j ∈ S
    · simp [C.SiegelImpl.rankIdentity, h, vS]
    · have hvj : v j = 0 := by
        by_contra h'
        exact h ((hmemS j).mpr h')
      simp [C.SiegelImpl.rankIdentity, h, hvj]
  have hSiegelIdentity_7 : ∀ i (u : S → L), R i ⬝ᵥ C.SiegelImpl.rankIdentity S u = B i ⬝ᵥ u :=
    fun i u => C.SiegelImpl.rankIdentityIdentity S u (R i)
  let hGt_43 : (S → L) → ((S → L) →ₗ[L] L) := fun c =>
    { toFun := fun u => u ⬝ᵥ c
      map_add' := fun u w => add_dotProduct u w c
      map_smul' := fun a u => by simp [smul_dotProduct] }
  obtain ⟨b, hbsub, hbspanImpl, hElimIdentity_4⟩ := exists_linearIndependent L (Set.range B)
  have hbfin : b.Finite := hElimIdentity_4.setFinite
  have : Fintype b := hbfin.fintype
  set t := Fintype.card b with ht
  let e := Fintype.equivFin b
  let A : Fin t → (S → L) := fun k => ((e.symm k : b) : S → L)
  have hA : LinearIndependent L A := hElimIdentity_4.comp _ e.symm.injective
  have hrangeA : Set.range A = b := by
    ext u
    constructor
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [A]⟩
  have hspanImpl : Submodule.span L (Set.range A) = Submodule.span L (Set.range B) := by
    rw [hrangeA, hbspanImpl]
  have hAB : ∀ k, ∃ i, B i = A k := fun k => hbsub (e.symm k).2
  have hEvalEval_4 : ∀ c : S → L, (∀ k, A k ⬝ᵥ c = 0) →
      ∀ u ∈ Submodule.span L (Set.range B), u ⬝ᵥ c = 0 := by
    intro c hc u hu
    rw [← hspanImpl] at hu
    have hle : Submodule.span L (Set.range A) ≤ LinearMap.ker (hGt_43 c) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (LinearMap.mem_ker.mpr (hc k) : A k ∈ LinearMap.ker (hGt_43 c))
    exact LinearMap.mem_ker.mp (hle hu)
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  have hCardIdentity_86 : Module.finrank L (S → L) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, hcardS]
  have hne_top : Submodule.span L (Set.range A) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single ⟨j0Impl, hUnivEqMemErase⟩ 1 : S → L) ∈ Submodule.span L (Set.range B) := by
      rw [← hspanImpl, htop]
      exact Submodule.mem_top
    have hz := hEvalEval_4 vS (fun k => ?_) _ hmem
    · rw [single_dotProduct, one_mul] at hz
      exact hj0 hz
    · obtain ⟨i, hi⟩ := hAB k
      rw [← hi, ← hSiegelIdentity_7, hSiegelIdentity_9, zMod_270 i]
  have htS : t < S.card := by
    have h1 := Submodule.finrank_lt hne_top
    rw [finrank_span_eq_card hA, Fintype.card_fin, hCardIdentity_86] at h1
    exact h1
  let φ : (S → L) →ₗ[L] (Fin t → L) := Matrix.mulVecLin (Matrix.of A)
  have hφ : ∀ u k, φ u k = A k ⬝ᵥ u := fun u k => rfl
  have hRingHomIdentity_14 : LinearMap.ker φ ≤ Submodule.span L {vS} := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hYMembership : ∀ k, A k ⬝ᵥ u = 0 := fun k => by rw [← hφ]; exact congrFun hu k
    have hBuImpl : ∀ i, B i ⬝ᵥ u = 0 :=
      fun i => hEvalEval_4 u hYMembership (B i) (Submodule.subset_span ⟨i, rfl⟩)
    have hl := hLogBound_36 (C.SiegelImpl.rankIdentity S u) (fun i => by rw [hSiegelIdentity_7]; exact hBuImpl i)
      (fun j hj => by simp [C.SiegelImpl.rankIdentity, hj])
    rw [Submodule.mem_span_singleton]
    refine ⟨C.SiegelImpl.rankIdentity S u j0Impl / v j0Impl, ?_⟩
    funext j
    have h1 := congrFun hl j.1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hj : C.SiegelImpl.rankIdentity S u j.1 = u j := by simp [C.SiegelImpl.rankIdentity, j.2]
    rw [hj] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact h1.symm
  have hvSImpl : vS ≠ 0 := by
    intro h
    apply hj0
    exact congrFun h ⟨j0Impl, hUnivEqMemErase⟩
  have hSLeMul : S.card ≤ t + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank L (LinearMap.range φ) ≤ t :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 : Module.finrank L (LinearMap.ker φ) ≤ 1 :=
      (Submodule.finrank_mono hRingHomIdentity_14).trans (finrank_span_singleton hvSImpl).le
    rw [hCardIdentity_86] at h1
    omega
  have hst : S.card = t + 1 := by omega
  have hcSImpl : Fintype.card S = t + 1 := by rw [hcardS, hst]
  let σ : Fin (t + 1) ≃ S := (Fintype.equivFinOfCardEq hcSImpl).symm
  let TotalDegreeValuationSubringCondition : Fin (t + 1) × Equiv.Perm (Fin t) → L :=
    fun x => ∏ k, A k (σ (x.1.succAbove (x.2 k)))
  let castInProof_2 : S × (Fin (t + 1) × Equiv.Perm (Fin t)) → L := fun p =>
    if σ p.2.1 = p.1 then (-1 : L) ^ (p.2.1 : ℕ) * ((Equiv.Perm.sign p.2.2 : ℤ) : L) else 0
  let c : S → L := fun j => ∑ x, castInProof_2 (j, x) * TotalDegreeValuationSubringCondition x
  let PrimrecConstCondition : (S → L) → Matrix (Fin (t + 1)) (Fin (t + 1)) L := fun u =>
    Matrix.of fun k l => (Fin.cons u A : Fin (t + 1) → S → L) k (σ l)
  have hdetImpl : ∀ u : S → L, u ⬝ᵥ c = (PrimrecConstCondition u).det := by
    intro u
    rw [Matrix.det_succ_row_zero]
    simp only [dotProduct, c, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_eq_single (σ l)]
    · simp [castInProof_2, TotalDegreeValuationSubringCondition, PrimrecConstCondition, Matrix.submatrix_apply, Units.smul_def]
      ring
    · intro j _ hj
      have hNeInProof : ¬ σ l = j := fun h => hj h.symm
      simp [castInProof_2, hNeInProof]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hasCompactSupportInProof_5 : ∀ k, A k ⬝ᵥ c = 0 := by
    intro k
    rw [hdetImpl]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
    funext l
    simp [PrimrecConstCondition]
  have hc : c ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : S → L, u ∉ Submodule.span L (Set.range A) := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun u _ => h u))
    have hli : LinearIndependent L (Fin.cons u A : Fin (t + 1) → S → L) :=
      linearIndependent_finCons.mpr ⟨hA, hu⟩
    let f := LinearEquiv.funCongrLeft L L σ
    have hLinearIndependentIdentity_2 : LinearIndependent L (fun k => PrimrecConstCondition u k) := by
      have heq : (fun k => PrimrecConstCondition u k) = f.toLinearMap ∘ Fin.cons u A := by
        funext k l
        rfl
      rw [heq]
      exact hli.map' f.toLinearMap f.ker
    have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp hLinearIndependentIdentity_2
    have hd : (PrimrecConstCondition u).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    intro h0
    apply hd
    rw [← hdetImpl, h0, dotProduct_zero]
  refine ⟨C.SiegelImpl.rankIdentity S c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    funext j
    have := congrFun h0 j.1
    simpa [C.SiegelImpl.rankIdentity, j.2] using this
  · intro i
    rw [hSiegelIdentity_7]
    exact hEvalEval_4 c hasCompactSupportInProof_5 (B i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C.SiegelImpl.logHeightIdentity_33]
    have h1 : logHeight c ≤ (totalWeight L : ℝ) *
        Real.log (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t))) + logHeight castInProof_2 + logHeight TotalDegreeValuationSubringCondition :=
      logHeight_linearMap_apply_le castInProof_2 TotalDegreeValuationSubringCondition
    have h2 : logHeight castInProof_2 ≤ 0 := by
      refine C.SiegelImpl.logHeightNonpos castInProof_2 (fun p => ?_)
      simp only [castInProof_2]
      split_ifs
      · right
        rcases neg_one_pow_eq_or L (p.2.1 : ℕ) with h | h <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign p.2.2) with h' | h' <;> simp [h, h']
      · left
        rfl
    have h3 : logHeight TotalDegreeValuationSubringCondition ≤ logHeight (fun f : Fin t → S => ∏ k, A k (f k)) := by
      have := logHeight_comp_le (fun x : Fin (t + 1) × Equiv.Perm (Fin t) =>
        fun k => σ (x.1.succAbove (x.2 k))) (fun f : Fin t → S => ∏ k, A k (f k))
      exact this
    rw [logHeight_fun_prod_eq (x := A) (ι := fun _ => S) (fun k => hA.ne_zero k)] at h3
    have h4 : ∀ k, logHeight (A k) ≤ J := by
      intro k
      obtain ⟨i, hi⟩ := hAB k
      rw [← hi]
      exact (logHeight_comp_le Subtype.val (R i)).trans (hR i)
    have h5 : ∑ k, logHeight (A k) ≤ t * J := by
      calc ∑ k, logHeight (A k) ≤ ∑ _k : Fin t, J := Finset.sum_le_sum (fun k _ => h4 k)
        _ = t * J := by simp
    have hCardEqCardLeUniv : S.card ≤ Fintype.card κ := Finset.card_le_univ S
    have h6Impl : (Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) : ℝ) ≤
        ((Fintype.card κ).factorial : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm,
        Fintype.card_fin, ← Nat.factorial_succ]
      exact_mod_cast Nat.factorial_le (by omega)
    have h7 : (t : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : t ≤ Fintype.card κ)
    have hpos : (0 : ℝ) < Nat.card (Fin (t + 1) × Equiv.Perm (Fin t)) := by
      exact_mod_cast Nat.card_pos
    have h8Impl := Real.log_le_log hpos h6Impl
    rw [NumberField.totalWeight_eq_finrank] at h1
    have h9Impl : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hA1 := mul_le_mul_of_nonneg_left h8Impl h9Impl
    have hA2 := mul_le_mul_of_nonneg_right h7 hJImpl
    linarith

namespace C.SiegelImpl

variable {L : Type} [Field L]

noncomputable def starRingEndEqPadicAlgCl (k bbImpl : ℕ) (c : Fin (k + 1) × Fin (bbImpl + 1) → L) : L[X][X] :=
  ∑ ijImpl, monomial (ijImpl.2 : ℕ) (monomial (ijImpl.1 : ℕ) (c ijImpl))

theorem boxMembership_6 (k bbImpl : ℕ) (c : Fin (k + 1) × Fin (bbImpl + 1) → L) : starRingEndEqPadicAlgCl k bbImpl c ∈ box k bbImpl := by
  rw [← ProjectiveLineDynamics.C.submoduleIffBox]
  refine Submodule.sum_mem _ (fun ijImpl _ => ?_)
  rw [ProjectiveLineDynamics.C.submoduleIffBox]
  exact ProjectiveLineDynamics.C.monomialMemBox (Nat.lt_succ_iff.mp ijImpl.1.2) (Nat.lt_succ_iff.mp ijImpl.2.2) _

theorem evalEvalEqSum (k bbImpl : ℕ) (c : Fin (k + 1) × Fin (bbImpl + 1) → L) (x y : L) :
    evalEval x y (starRingEndEqPadicAlgCl k bbImpl c) = ∑ ijImpl, c ijImpl * (x ^ (ijImpl.1 : ℕ) * y ^ (ijImpl.2 : ℕ)) := by
  unfold starRingEndEqPadicAlgCl
  rw [evalEval_finsetSum]
  refine Finset.sum_congr rfl (fun ijImpl _ => ?_)
  simp [evalEval, eval_monomial]
  ring

theorem minpolyEqAeval_2 (k bbImpl : ℕ) (c : Fin (k + 1) × Fin (bbImpl + 1) → L) (i0 : Fin (k + 1))
    (j0Impl : Fin (bbImpl + 1)) : ((starRingEndEqPadicAlgCl k bbImpl c).coeff j0Impl).coeff i0 = c (i0, j0Impl) := by
  simp only [starRingEndEqPadicAlgCl, finsetSum_coeff]
  rw [Finset.sum_eq_single (i0, j0Impl)]
  · simp
  · rintro ⟨i, j⟩ _ hij
    by_cases hj : (j : ℕ) = j0Impl
    · have hi : (i : ℕ) ≠ i0 := fun hi => hij (Prod.ext (Fin.ext hi) (Fin.ext hj))
      simp [coeff_monomial, hj, hi]
    · simp [coeff_monomial, hj]
  · simp

theorem cEqZero_18 {k bbImpl : ℕ} {c : Fin (k + 1) × Fin (bbImpl + 1) → L}
    (h : starRingEndEqPadicAlgCl k bbImpl c = 0) : c = 0 := by
  funext ijImpl
  rw [← minpolyEqAeval_2 k bbImpl c ijImpl.1 ijImpl.2, h]
  simp

theorem addIdentity_972 (k bbImpl : ℕ) (f g : Fin (k + 1) × Fin (bbImpl + 1) → L) :
    starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => f ijImpl + g ijImpl) = starRingEndEqPadicAlgCl k bbImpl f + starRingEndEqPadicAlgCl k bbImpl g := by
  simp only [starRingEndEqPadicAlgCl, map_add, Finset.sum_add_distrib]

theorem smulSumSmulMonomialGt (k bbImpl : ℕ) (a : L) (f : Fin (k + 1) × Fin (bbImpl + 1) → L) :
    starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => a • f ijImpl) = a • starRingEndEqPadicAlgCl k bbImpl f := by
  simp only [starRingEndEqPadicAlgCl, Finset.smul_sum, smul_monomial]

noncomputable def toFunMapAdd_18 (k bbImpl n : ℕ) : (Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) →ₗ[L] L[X][X] where
  toFun c := starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (1, ijImpl)) * (X : L[X][X]) ^ n - starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (0, ijImpl))
  map_add' c d := by
    simp only [Pi.add_apply, addIdentity_972]
    ring
  map_smul' a c := by
    simp only [Pi.smul_apply, smulSumSmulMonomialGt, RingHom.id_apply]
    rw [smul_sub, smul_mul_assoc]

theorem powIdentity_958 (k bbImpl n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) :
    toFunMapAdd_18 k bbImpl n c = starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (1, ijImpl)) * (X : L[X][X]) ^ n -
      starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (0, ijImpl)) := rfl

theorem powMemBox_2 (n : ℕ) : (X : L[X][X]) ^ n ∈ box 0 n := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap ((X : L[X][X]) ^ n)).natDegree ≤ 0
    rw [map_pow, Bivariate.swap_Y, ← C_pow, natDegree_C]
  · show ((X : L[X][X]) ^ n).natDegree ≤ n
    rw [natDegree_X_pow]

theorem boxMembership_9 (k bbImpl n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) :
    toFunMapAdd_18 k bbImpl n c ∈ box k (n + bbImpl) := by
  rw [powIdentity_958, ← ProjectiveLineDynamics.C.submoduleIffBox]
  refine Submodule.sub_mem _ ?_ ?_
  · have := ProjectiveLineDynamics.C.mulMemBox (boxMembership_6 k bbImpl (fun ijImpl => c (1, ijImpl))) (powMemBox_2 (L := L) n)
    exact ProjectiveLineDynamics.C.boxInclusion (by omega) (by omega) this
  · exact ProjectiveLineDynamics.C.boxInclusion le_rfl (by omega) (boxMembership_6 k bbImpl _)

def siegel_16 (x y : L) (k bbImpl n : ℕ) : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L := fun p =>
  if p.1 = 0 then -(x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ)) else x ^ (p.2.1 : ℕ) * y ^ (p.2.2 : ℕ) * y ^ n

theorem evalEvalIdentity_4 (x y : L) (k bbImpl n : ℕ) (c : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) :
    siegel_16 x y k bbImpl n ⬝ᵥ c = evalEval x y (toFunMapAdd_18 k bbImpl n c) := by
  rw [powIdentity_958, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, evalEvalEqSum, evalEvalEqSum]
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul, sub_eq_neg_add,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl (fun ijImpl _ => ?_) <;> simp [siegel_16] <;> ring

theorem prodEqPow_11 (x : L) (p i : ℕ) (hi : i ≤ p) :
    ∏ a : Fin p, (if (a : ℕ) < i then x else 1) = x ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun a => if a < i then x else 1) p, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have : (Finset.range p).filter (fun a => a < i) = Finset.range i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem logHeightBound_15 [NumberField L] (x y : L) (p q : ℕ) :
    logHeight (fun ijImpl : Fin (p + 1) × Fin (q + 1) => x ^ (ijImpl.1 : ℕ) * y ^ (ijImpl.2 : ℕ)) ≤
      p * logHeight₁ x + q * logHeight₁ y := by
  classical
  let W : Fin p ⊕ Fin q → Fin 2 → L := fun a => Sum.elim (fun _ => ![x, 1]) (fun _ => ![y, 1]) a
  let g : Fin (p + 1) × Fin (q + 1) → (Fin p ⊕ Fin q → Fin 2) := fun ijImpl a =>
    Sum.elim (fun a : Fin p => if (a : ℕ) < ijImpl.1 then (0 : Fin 2) else 1)
      (fun b : Fin q => if (b : ℕ) < ijImpl.2 then (0 : Fin 2) else 1) a
  have hW : ∀ a, W a ≠ 0 := by
    intro a h
    have := congrFun h 1
    cases a <;> simp [W] at this
  have hcomp : (fun ijImpl : Fin (p + 1) × Fin (q + 1) => x ^ (ijImpl.1 : ℕ) * y ^ (ijImpl.2 : ℕ)) =
      (fun I : Fin p ⊕ Fin q → Fin 2 => ∏ a, W a (I a)) ∘ g := by
    funext ijImpl
    simp only [Function.comp_apply, Fintype.prod_sum_type, W, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prodEqPow_11 x p ijImpl.1 (Nat.lt_succ_iff.mp ijImpl.1.2),
      ← prodEqPow_11 y q ijImpl.2 (Nat.lt_succ_iff.mp ijImpl.2.2)]
    congr 1 <;> refine Finset.prod_congr rfl (fun a _ => ?_) <;> split_ifs <;> simp
  rw [hcomp]
  refine (logHeight_comp_le g _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := W) (ι := fun _ => Fin 2) hW, Fintype.sum_sum_type]
  simp [W, ← logHeight₁_eq_logHeight]

theorem logHeightBound_79 [NumberField L] (x y : L) (k bbImpl n : ℕ) :
    logHeight (siegel_16 x y k bbImpl n) ≤ k * logHeight₁ x + ((n + bbImpl : ℕ) : ℝ) * logHeight₁ y := by
  classical
  let g : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → Fin (k + 1) × Fin (n + bbImpl + 1) := fun p =>
    (p.2.1, if p.1 = 0 then ⟨p.2.2, by have := p.2.2.isLt; omega⟩
      else ⟨p.2.2 + n, by have := p.2.2.isLt; omega⟩)
  let sg : Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L := fun p => if p.1 = 0 then -1 else 1
  have heq : siegel_16 x y k bbImpl n =
      sg * ((fun ijImpl : Fin (k + 1) × Fin (n + bbImpl + 1) => x ^ (ijImpl.1 : ℕ) * y ^ (ijImpl.2 : ℕ)) ∘ g) := by
    funext p
    by_cases h : p.1 = 0
    · simp [siegel_16, sg, g, h]
    · simp [siegel_16, sg, g, h, pow_add, mul_assoc]
  rw [heq]
  refine (logHeight_mul_le _ _).trans ?_
  have h1 : logHeight sg ≤ 0 := logHeightNonpos sg (fun p => by
    by_cases h : p.1 = 0 <;> simp [sg, h])
  have h2 := (logHeight_comp_le g _).trans (logHeightBound_15 x y k (n + bbImpl))
  linarith

theorem logLePow_15 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (N : ℝ) ≤ N := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  nlinarith

end C.SiegelImpl

theorem matrixLeSubmodule {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {submoduleInProof : L[X][X]}
    (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (ZsImpl : Finset (L × L)) (hZImpl : ∀ z ∈ ZsImpl, z ∈ polynomialEvalEval submoduleInProof)
    (hh : ∀ z ∈ ZsImpl, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < ZsImpl.card) :
    ∃ matrixInProof_7 : Finset (L × L), matrixInProof_7.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ polynomialEvalEval submoduleInProof, z ∉ matrixInProof_7 →
      (natDegreeInProof_2 submoduleInProof : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.2 ≤
        (mvPolynomialLeOne submoduleInProof : ℝ) * M * logHeight₁ z.1 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨hirr, ha1Impl, ham, hb1, hbmImpl⟩ := submoduleInProof_682
  have hSubmoduleIdentity_92 : IrreducibleSubmoduleCondition m submoduleInProof := ⟨hirr, ha1Impl, ham, hb1, hbmImpl⟩
  have hSubmoduleNeNeZero : submoduleInProof ≠ 0 := hirr.ne_zero
  have hn0Impl : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hU0Impl : 0 < U := lt_of_lt_of_le hn0Impl hU
  by_cases hM : M ≤ 1
  · refine ⟨∅, by simp, fun z _ _ => ?_⟩
    have hx := zero_le_logHeight₁ z.1
    have hy := zero_le_logHeight₁ z.2
    have hMr : (M : ℝ) ≤ 1 := by exact_mod_cast hM
    have hb : (0 : ℝ) ≤ natDegreeInProof_2 submoduleInProof := Nat.cast_nonneg _
    have h2 : 0 ≤ (mvPolynomialLeOne submoduleInProof : ℝ) * M * logHeight₁ z.1 := by positivity
    have h3 : (0 : ℝ) ≤ 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
    nlinarith [mul_nonneg hb hy]
  have hM2 : 2 ≤ M := by omega
  obtain ⟨a, ha⟩ : ∃ a, mvPolynomialLeOne submoduleInProof = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, natDegreeInProof_2 submoduleInProof = b := ⟨_, rfl⟩
  rw [ha] at ha1Impl ham
  rw [hb] at hb1 hbmImpl
  obtain ⟨bbImpl, rfl⟩ : ∃ bbImpl, b = bbImpl + 1 := ⟨b - 1, by omega⟩
  rw [ha, hb]
  obtain ⟨k, hk⟩ : ∃ k, k = a * M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (bbImpl + 1) * M := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans ha1Impl ham
  have injRingHom : k ≤ m * M := by rw [hk]; exact Nat.mul_le_mul_right M ham
  have hnm : n ≤ m * M := by rw [hn]; exact Nat.mul_le_mul_right M hbmImpl
  have hak : a ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right a (by omega)
  have hbnImpl : bbImpl + 1 ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmM : m ≤ m * M := Nat.le_mul_of_pos_right m (by omega)
  let psImpl := C.SiegelImpl.toFunMapAdd_18 (L := L) k bbImpl n
  have hvan : ∀ c, submoduleInProof ∣ psImpl c → ∀ z ∈ polynomialEvalEval submoduleInProof, evalEval z.1 z.2 (psImpl c) = 0 := by
    intro c hd z hz
    obtain ⟨r, hr⟩ := hd
    rw [hr, evalEval_mul, show evalEval z.1 z.2 submoduleInProof = 0 from hz, zero_mul]
  have hW : (k + 1) * (n + bbImpl + 1) - (k + 1 - mvPolynomialLeOne submoduleInProof) * (n + bbImpl + 1 - natDegreeInProof_2 submoduleInProof) <
      Module.finrank L (Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ha, hb]
    have e1 : n + bbImpl + 1 - (bbImpl + 1) = n := by omega
    rw [e1]
    obtain ⟨d, hd⟩ : ∃ d, k + 1 = d + a := ⟨k + 1 - a, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have e2 : (d + a) * (n + bbImpl + 1) = d * n + (a * n + (d + a) * (bbImpl + 1)) := by ring
    rw [e2, Nat.add_sub_cancel_left]
    have e3Impl : a * n = k * (bbImpl + 1) := by rw [hn, hk]; ring
    have e4 : (d + a) * (bbImpl + 1) = k * (bbImpl + 1) + (bbImpl + 1) := by rw [← hd]; ring
    rw [e3Impl, e4]
    generalize k * (bbImpl + 1) = P
    omega
  obtain ⟨c0, hc0, hEvalEval_7⟩ := MvPolynomialAlgebraicNumbers hSubmoduleNeNeZero (p := k) (q := n + bbImpl) (by rw [ha]; exact hak)
    (by rw [hb]; omega) psImpl (C.SiegelImpl.boxMembership_9 k bbImpl n) hW
  let R : ZsImpl → (Fin 2 × (Fin (k + 1) × Fin (bbImpl + 1)) → L) :=
    fun z => C.SiegelImpl.siegel_16 z.1.1 z.1.2 k bbImpl n
  let J : ℝ := 2 * U * ((k : ℝ) + ((n + bbImpl : ℕ) : ℝ))
  have hJdef : J = 2 * U * ((k : ℝ) + ((n + bbImpl : ℕ) : ℝ)) := rfl
  have hJImpl : 0 ≤ J := by positivity
  have hR : ∀ z, logHeight (R z) ≤ J := by
    intro z
    obtain ⟨h1, h2⟩ := hh z.1 z.2
    have h0 := C.SiegelImpl.logHeightBound_79 z.1.1 z.1.2 k bbImpl n
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hCoeffNeMapZero : (0 : ℝ) ≤ ((n + bbImpl : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left h1 hk0Impl
    have e2 := mul_le_mul_of_nonneg_left h2 hCoeffNeMapZero
    show logHeight (C.SiegelImpl.siegel_16 z.1.1 z.1.2 k bbImpl n) ≤ 2 * U * ((k : ℝ) + ((n + bbImpl : ℕ) : ℝ))
    nlinarith
  obtain ⟨c, hc, hTotalDegreeLePow, hch⟩ := logHeightDistinct R J hJImpl hR ⟨c0, hc0, fun z => by
    show C.SiegelImpl.siegel_16 z.1.1 z.1.2 k bbImpl n ⬝ᵥ c0 = 0
    rw [C.SiegelImpl.evalEvalIdentity_4]
    exact hvan c0 hEvalEval_7 z.1 (hZImpl z.1 z.2)⟩
  have hcountImpl : m ^ 2 * (k + (n + bbImpl)) ≤ 3 * m ^ 3 * M := by
    have h1 : k + (n + bbImpl) ≤ 3 * (m * M) := by linarith
    calc m ^ 2 * (k + (n + bbImpl)) ≤ m ^ 2 * (3 * (m * M)) := Nat.mul_le_mul_left _ h1
      _ = 3 * m ^ 3 * M := by ring
  have hdvd : submoduleInProof ∣ psImpl c := by
    by_contra hnd
    have h1 := C2Impl hSubmoduleIdentity_92 (C.SiegelImpl.boxMembership_9 k bbImpl n c) hnd ZsImpl (fun z hz => ⟨hZImpl z hz, by
      show evalEval z.1 z.2 (psImpl c) = 0
      rw [← C.SiegelImpl.evalEvalIdentity_4]
      exact hTotalDegreeLePow ⟨z, hz⟩⟩)
    exact absurd (h1.trans hcountImpl) (not_le.mpr hcard)
  have finsuppSingle_53 : ∀ G ∈ box k bbImpl, submoduleInProof ∣ G → G = 0 := by
    intro G hG hd
    by_contra hG0Impl
    obtain ⟨r, rfl⟩ := hd
    have hr : r ≠ 0 := right_ne_zero_of_mul hG0Impl
    have h1 := hG.2
    rw [ProjectiveLineDynamics.C.mulEqAdd_16 hSubmoduleNeNeZero hr, hb] at h1
    omega
  set colIdentityMemValuationSubring := C.SiegelImpl.starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (1, ijImpl)) with siegel_19
  set P0 := C.SiegelImpl.starRingEndEqPadicAlgCl k bbImpl (fun ijImpl => c (0, ijImpl)) with siegel_20
  have hSiegelIdentity_8 : psImpl c = colIdentityMemValuationSubring * (X : L[X][X]) ^ n - P0 := C.SiegelImpl.powIdentity_958 k bbImpl n c
  have hP1 : colIdentityMemValuationSubring ≠ 0 := by
    intro h0
    have hd0Impl : submoduleInProof ∣ P0 := by
      have h1 : psImpl c = -P0 := by rw [hSiegelIdentity_8, h0, zero_mul, zero_sub]
      rw [h1] at hdvd
      exact dvd_neg.mp hdvd
    have hz0Impl := C.SiegelImpl.cEqZero_18 (finsuppSingle_53 P0 (C.SiegelImpl.boxMembership_6 k bbImpl _) hd0Impl)
    have hz1Impl := C.SiegelImpl.cEqZero_18 h0
    apply hc
    funext p
    obtain ⟨r, ijImpl⟩ := p
    fin_cases r
    · exact congrFun hz0Impl ijImpl
    · exact congrFun hz1Impl ijImpl
  have hPrimeNatAbs : ¬ submoduleInProof ∣ colIdentityMemValuationSubring := fun hd => hP1 (finsuppSingle_53 colIdentityMemValuationSubring (C.SiegelImpl.boxMembership_6 k bbImpl _) hd)
  have hPowIdentity_384 : m ^ 2 * (k + bbImpl) ≤ 3 * m ^ 3 * M :=
    (Nat.mul_le_mul_left _ (by omega)).trans hcountImpl
  have hfin : {z : L × L | z ∈ polynomialEvalEval submoduleInProof ∧ z ∈ polynomialEvalEval colIdentityMemValuationSubring}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (k + bbImpl) + 1)
    have h1 := C2Impl hSubmoduleIdentity_92 (C.SiegelImpl.boxMembership_6 k bbImpl _) hPrimeNatAbs t
      (fun z hz => ht (Finset.mem_coe.mpr hz))
    rw [htc] at h1
    exact Nat.not_succ_le_self _ h1
  refine ⟨hfin.toFinset, ?_, fun z hz hEIdentity_2 => ?_⟩
  · exact (C2Impl hSubmoduleIdentity_92 (C.SiegelImpl.boxMembership_6 k bbImpl _) hPrimeNatAbs hfin.toFinset
      (fun z hz => (Set.Finite.mem_toFinset hfin).mp hz)).trans hPowIdentity_384
  have hEvalEvalDistinct : evalEval z.1 z.2 colIdentityMemValuationSubring ≠ 0 := by
    intro h0
    exact hEIdentity_2 ((Set.Finite.mem_toFinset hfin).mpr ⟨hz, h0⟩)
  have hEvalEval := hvan c hdvd z hz
  rw [hSiegelIdentity_8, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_X, sub_eq_zero] at hEvalEval
  have hynImpl : z.2 ^ n = evalEval z.1 z.2 P0 / evalEval z.1 z.2 colIdentityMemValuationSubring := by
    rw [eq_div_iff hEvalEvalDistinct, mul_comm, hEvalEval]
  have hmainImpl : (n : ℝ) * logHeight₁ z.2 ≤ (Module.finrank ℚ L : ℝ) *
      Real.log (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) + logHeight c +
        ((k : ℝ) * logHeight₁ z.1 + (bbImpl : ℝ) * logHeight₁ z.2) := by
    rw [← logHeight₁_pow, hynImpl, logHeight₁_div_eq_logHeight]
    have periodPair : ![evalEval z.1 z.2 P0, evalEval z.1 z.2 colIdentityMemValuationSubring] = fun r : Fin 2 =>
        ∑ ijImpl : Fin (k + 1) × Fin (bbImpl + 1), c (r, ijImpl) * (z.1 ^ (ijImpl.1 : ℕ) * z.2 ^ (ijImpl.2 : ℕ)) := by
      funext r
      fin_cases r
      · simp [P0, C.SiegelImpl.evalEvalEqSum]
      · simp [colIdentityMemValuationSubring, C.SiegelImpl.evalEvalEqSum]
    rw [periodPair]
    have h1 := logHeight_linearMap_apply_le c
      (fun ijImpl : Fin (k + 1) × Fin (bbImpl + 1) => z.1 ^ (ijImpl.1 : ℕ) * z.2 ^ (ijImpl.2 : ℕ))
    have h2 := C.SiegelImpl.logHeightBound_15 z.1 z.2 k bbImpl
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h1
    linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hch
  have hZeroLeLogHeightIdentity := zero_le_logHeight₁ z.1
  have hZeroLeLogHeightIdentity_2 := zero_le_logHeight₁ z.2
  have onePoint_35 : 2 * ((k + 1) * (bbImpl + 1)) ≤ 3 * m ^ 2 * M := by
    have h1 : (k + 1) * (bbImpl + 1) ≤ (m * M + 1) * m := Nat.mul_le_mul (by omega) hbmImpl
    nlinarith [Nat.mul_le_mul_left (m ^ 2) hM2, Nat.mul_le_mul_left m hm1]
  have hPowIdentity_934 : m ^ 2 * M ≤ m ^ 4 * M ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hm1 (by norm_num)) (Nat.le_self_pow (by norm_num) M)
  have hPowIdentity_187 : 2 * ((k + 1) * (bbImpl + 1)) ≤ 3 * m ^ 4 * M ^ 2 := by nlinarith
  have hCardEqBy_56 : (2 * ((k + 1) * (bbImpl + 1))) ^ 2 ≤ 9 * m ^ 4 * M ^ 2 := by
    calc (2 * ((k + 1) * (bbImpl + 1))) ^ 2 ≤ (3 * m ^ 2 * M) ^ 2 := Nat.pow_le_pow_left onePoint_35 2
      _ = 9 * m ^ 4 * M ^ 2 := by ring
  have hAddIdentity_86 : 2 * ((k + 1) * (bbImpl + 1)) * (k + (n + bbImpl)) ≤ 9 * m ^ 4 * M ^ 2 := by
    have h1 : k + (n + bbImpl) ≤ 3 * (m * M) := by linarith
    have ltTransPolynomialIdentityLt : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc 2 * ((k + 1) * (bbImpl + 1)) * (k + (n + bbImpl)) ≤ (3 * m ^ 2 * M) * (3 * (m * M)) :=
          Nat.mul_le_mul onePoint_35 h1
      _ = 9 * m ^ 3 * M ^ 2 := by ring
      _ ≤ 9 * m ^ 4 * M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 ltTransPolynomialIdentityLt)
  have hPowEqBy_323 : ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hPowIdentity_187
  have hPowEqBy_523 : ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hCardEqBy_56
  have hAddBound_50 : ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) * ((k : ℝ) + ((n + bbImpl : ℕ) : ℝ)) ≤
      9 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
    exact_mod_cast hAddIdentity_86
  have logInProof_152 : Real.log (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hp
    have h2 : (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) ≤ ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1) * (bbImpl + 1) ≤ 2 * ((k + 1) * (bbImpl + 1)))
    linarith
  have hLogEqLogLeLog_19 : 0 ≤ Real.log (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hLogIdentity_3 := C.SiegelImpl.logLePow_15 (2 * ((k + 1) * (bbImpl + 1)))
  have hLogEqLogNonneg_9 : 0 ≤ Real.log (((2 * ((k + 1) * (bbImpl + 1))).factorial : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have p1 : (Module.finrank ℚ L : ℝ) * Real.log (((k + 1) * (bbImpl + 1) : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) := mul_le_mul hU logInProof_152 hLogEqLogLeLog_19 hU0Impl.le
  have p2 : (Module.finrank ℚ L : ℝ) * Real.log (((2 * ((k + 1) * (bbImpl + 1))).factorial : ℕ) : ℝ) ≤
      U * ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) ^ 2 := mul_le_mul hU hLogIdentity_3 hLogEqLogNonneg_9 hU0Impl.le
  have p3Impl : ((2 * ((k + 1) * (bbImpl + 1)) : ℕ) : ℝ) * J ≤ 18 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
    rw [hJdef]
    have := mul_le_mul_of_nonneg_left hAddBound_50 hU0Impl.le
    linarith
  have primrecGtPair := mul_le_mul_of_nonneg_left hPowEqBy_323 hU0Impl.le
  have primrecGt := mul_le_mul_of_nonneg_left hPowEqBy_523 hU0Impl.le
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by positivity
  have finrankIdentity_2 : (n : ℝ) = ((bbImpl : ℝ) + 1) * M := by rw [hn]; push_cast; ring
  have rk : (k : ℝ) = (a : ℝ) * M := by rw [hk]; push_cast; ring
  rw [finrankIdentity_2, rk] at hmainImpl
  push_cast
  linarith

theorem matrixLeSubmodule.swap {L : Type} [Field L] [NumberField L] {m M : ℕ} {U : ℝ} {submoduleInProof : L[X][X]}
    (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) (hU : (Module.finrank ℚ L : ℝ) ≤ U)
    (ZsImpl : Finset (L × L)) (hZImpl : ∀ z ∈ ZsImpl, z ∈ polynomialEvalEval submoduleInProof)
    (hh : ∀ z ∈ ZsImpl, logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U)
    (hcard : 3 * m ^ 3 * M < ZsImpl.card) :
    ∃ matrixInProof_7 : Finset (L × L), matrixInProof_7.card ≤ 3 * m ^ 3 * M ∧ ∀ z ∈ polynomialEvalEval submoduleInProof, z ∉ matrixInProof_7 →
      (mvPolynomialLeOne submoduleInProof : ℝ) * ((M : ℝ) - 1) * logHeight₁ z.1 ≤
        (natDegreeInProof_2 submoduleInProof : ℝ) * M * logHeight₁ z.2 + 44 * (m : ℝ) ^ 4 * (M : ℝ) ^ 2 * U := by
  classical
  obtain ⟨matrixInProof_7, hEx, hMatrixImage⟩ := matrixLeSubmodule (ProjectiveLineDynamics.C.bivariateIffSubmodule.mpr submoduleInProof_682) hU (ZsImpl.image Prod.swap)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [ProjectiveLineDynamics.C.bivariateIffSwap, Prod.swap_swap]
      exact hZImpl w hw)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(hh w hw).2, (hh w hw).1⟩)
    (by rw [Finset.card_image_of_injective _ Prod.swap_injective]; exact hcard)
  refine ⟨matrixInProof_7.image Prod.swap, Finset.card_image_le.trans hEx, fun z hz hEIdentity_2 => ?_⟩
  have h1 := hMatrixImage z.swap (by rw [ProjectiveLineDynamics.C.bivariateIffSwap, Prod.swap_swap]; exact hz)
    (fun h => hEIdentity_2 (Finset.mem_image.mpr ⟨z.swap, h, Prod.swap_swap z⟩))
  rw [ProjectiveLineDynamics.C.bivariateIdentity, ProjectiveLineDynamics.C.bivariateIdentity_2] at h1
  simpa using h1

end ProjectiveLineDynamics

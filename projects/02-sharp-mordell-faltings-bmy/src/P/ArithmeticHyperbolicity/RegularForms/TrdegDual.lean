import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace trdegDual

open Arithmetic.V.SchemeSetting

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exteriorPowerIdentity_5 (p : ℕ) (a : K) (w : Fin p → K) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold wedgeD
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem valueEqZero_1251 (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [exteriorPowerIdentity_5]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem wedgeDCons (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • wedgeD L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • wedgeD L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [exteriorPowerIdentity_5, exteriorPowerIdentity_5, exteriorPowerIdentity_5, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem kaehlerDifferentialEqZero_4 [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem valueEqZero_1363 {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    natDegreeIdentity L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold natDegreeIdentity
  exact Finset.sum_eq_zero fun a _ => by rw [valueEqZero_1251 p s (y a) h, smul_zero]

theorem mulIdentity_68 {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    natDegreeIdentity L (fun a => u * c a) y = u • natDegreeIdentity L c y := by
  simp [natDegreeIdentity, Finset.smul_sum, mul_smul]

end

theorem aMemO_3 {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end trdegDual

namespace trdegDual

open Arithmetic.V.SchemeSetting

theorem sizeBound {hLNonneg K K' : Type} [Field hLNonneg] [CharZero hLNonneg] [Field K] [Algebra hLNonneg K] [Field K']
    [Algebra hLNonneg K'] [Algebra K K'] [IsScalarTower hLNonneg K K'] [Algebra.IsAlgebraic K K']
    (trdeg : ModelHasTrdegCondition_2) (submonoidCondition_2 : SubalgebraIsFractionRingCondition_3) (dual : Dual) (extend : SpaceAnalyticAtCondition)
    (hX : Nonempty (Model hLNonneg K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : natDegreeIdentity hLNonneg (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    natDegreeIdentity hLNonneg c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg hLNonneg K hX
  obtain ⟨D, hD⟩ := (dual hLNonneg K n z).1 hz
  have hz' : IsTranscendenceBasis hLNonneg (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual hLNonneg K' n _).1 hz'
  have fIdentity : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend hLNonneg K hLNonneg K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply hLNonneg K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have hMatrixGt : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (adjugateEqPerm (D ∘ J) v) = adjugateEqPerm (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold adjugateEqPerm
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [fIdentity]
  have h0 : natDegreeIdentity hLNonneg (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [natDegreeIdentity]
  have hK' := ((submonoidCondition_2 hLNonneg K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((submonoidCondition_2 hLNonneg K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hMatrixGt, Fin.comp_cons]
      rfl)
  rw [key]
  simp [natDegreeIdentity]

theorem algebraMapGt_28 {hLNonneg K K' : Type} [Field hLNonneg] [Field K] [Algebra hLNonneg K] [Field K']
    [Algebra hLNonneg K'] [Algebra K K'] [IsScalarTower hLNonneg K K'] (root : SubmonoidMatrixSubmoduleIdealData) (transport : MatrixCondition_5)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (differentiableOnEqExp : ∀ O : ValuationSubring K, (∀ a : hLNonneg, algebraMap hLNonneg K a ∈ O) →
      PiTensorProductTprodCondition O (aevalNeIdeal (m + 1) (natDegreeIdentity hLNonneg c y) g))
    (O' : ValuationSubring K') (hO' : ∀ a : hLNonneg, algebraMap hLNonneg K' a ∈ O') :
    AevalConditionMatrixDetCondition O' (natDegreeIdentity hLNonneg (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : hLNonneg, algebraMap hLNonneg K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hO' a
  obtain ⟨t1, c1, y1Impl, hc1, he⟩ := root hLNonneg K p m (O'.comap φ) (natDegreeIdentity hLNonneg c y) g hg (differentiableOnEqExp _ hO)
  have ht := transport hLNonneg K hLNonneg K' φ p t t1 c y (fun a => c1 a / ∏ i, y1Impl a i) y1Impl
    (fun a => ⟨a, IsScalarTower.algebraMap_apply hLNonneg K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (y1Impl a i), fun a => ?_, ?_⟩
  · apply aMemO_3 _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [mulIdentity_68]
    change u • natDegreeIdentity hLNonneg (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← mulIdentity_68]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end trdegDual

namespace trdegDual

open Arithmetic.V.SchemeSetting

theorem modelIntermediateField {hLNonneg K Ω : Type} [Field hLNonneg] [Field K] [Algebra hLNonneg K] [Field Ω] [Algebra K Ω]
    [Algebra hLNonneg Ω] [IsScalarTower hLNonneg K Ω] (X : Model hLNonneg K) (tendstoGtAtTop hValueNonneg_29 : Ω) (hr : tendstoGtAtTop ≠ 0)
    (hσ : hValueNonneg_29 ≠ 0) : Nonempty (Model hLNonneg (IntermediateField.adjoin K ({tendstoGtAtTop, hValueNonneg_29} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({tendstoGtAtTop, hValueNonneg_29} : Set Ω)
  let r : E := ⟨tendstoGtAtTop, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨hValueNonneg_29, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have aevalInProof_84 : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin hLNonneg (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin hLNonneg (Set.range X.x) :=
        X.adjoin_x ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom hLNonneg K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({tendstoGtAtTop, hValueNonneg_29} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have hABound_2 : r ∈ A := IntermediateField.subset_adjoin hLNonneg _ ⟨_, hxr⟩
      have hMulEqSubMem : σ ∈ A := IntermediateField.subset_adjoin hLNonneg _ ⟨_, aevalInProof_84⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, hABound_2, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, hMulEqSubMem, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', heImpl, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ heImpl

end trdegDual

namespace trdegDual

open Arithmetic.V.SchemeSetting

section

variable {hLNonneg E : Type} [Field hLNonneg] [Field E] [Algebra hLNonneg E]

theorem valueEqZero_1369 {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, wedgeD hLNonneg (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, wedgeD hLNonneg (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    natDegreeIdentity hLNonneg c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD hLNonneg (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • wedgeD hLNonneg (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • wedgeD hLNonneg (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => wedgeDCons p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • natDegreeIdentity hLNonneg c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← mulIdentity_68]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem valueEqZero_342 {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : natDegreeIdentity hLNonneg c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    natDegreeIdentity hLNonneg c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD hLNonneg (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • wedgeD hLNonneg (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [wedgeDCons p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold natDegreeIdentity at h ⊢
  calc ∑ a, c a • wedgeD hLNonneg (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • wedgeD hLNonneg (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end trdegDual

namespace trdegDual

open Arithmetic.V.SchemeSetting

theorem rangeEqIdeal {hLNonneg K : Type} [Field hLNonneg] [Algebra hLNonneg ℂ] [CharZero hLNonneg] [Field K] [Algebra hLNonneg K]
    (trdeg : ModelHasTrdegCondition_2) (submonoidCondition_2 : SubalgebraIsFractionRingCondition_3) (dual : Dual) (transport : MatrixCondition_5) (extend : SpaceAnalyticAtCondition)
    (root : SubmonoidMatrixSubmoduleIdealData) (integralExistsLift_6 : ModelValuationSubringCondition_5) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (Model hLNonneg K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (differentiableOnEqExp : ∀ O : ValuationSubring K, (∀ a : hLNonneg, algebraMap hLNonneg K a ∈ O) →
      PiTensorProductTprodCondition O (aevalNeIdeal (m + 1) (natDegreeIdentity hLNonneg c y) f) ∧
        PiTensorProductTprodCondition O (aevalNeIdeal (m + 1) (natDegreeIdentity hLNonneg c y) (s * f))) :
    natDegreeIdentity hLNonneg c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨tendstoGtAtTop, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have hTransport : tendstoGtAtTop ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have hCoeffDistinct_6 : hValueNonneg_29 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at algebraMapInProof_146
    exact hs algebraMapInProof_146
  set E := IntermediateField.adjoin K ({tendstoGtAtTop, hValueNonneg_29} : Set (AlgebraicClosure K))
  have hBaseChangeIdentity_3 : Nonempty (Model hLNonneg E) := modelIntermediateField hX.some tendstoGtAtTop hValueNonneg_29 hTransport hCoeffDistinct_6
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨tendstoGtAtTop, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨hValueNonneg_29, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext algebraMapInProof_146
  have hr1 : r ≠ 0 := fun h => hTransport (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := integralExistsLift_6 hLNonneg E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) hBaseChangeIdentity_3
    (fun O' hO' => algebraMapGt_28 root transport c y f r hf hr (fun O hO => (differentiableOnEqExp O hO).1) O' hO')
  have h2 := integralExistsLift_6 hLNonneg E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) hBaseChangeIdentity_3
    (fun O' hO' => algebraMapGt_28 root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (differentiableOnEqExp O hO).2) O' hO')
  have h3 := valueEqZero_1369 σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply sizeBound (K' := E) trdeg submonoidCondition_2 dual extend hX c y s
  exact valueEqZero_342 m σ (φ s) hσ _ _ h3

end trdegDual

theorem trdegDual : DualMatrixConditionCondition := by
  intro trdeg submonoidCondition_2 dual transport extend root implicitInProof_4 integralExistsLift_6 L K _ _ _ _ p m t c y f s
    hX hf differentiableOnEqExp
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact trdegDual.valueEqZero_1363 c y s (trdegDual.kaehlerDifferentialEqZero_4 hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := implicitInProof_4 L K p (natDegreeIdentity L c y) f fun O hO => (differentiableOnEqExp O hO).1
      have h2 := implicitInProof_4 L K p (natDegreeIdentity L c y) (s * f) fun O hO => (differentiableOnEqExp O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact trdegDual.rangeEqIdeal trdeg submonoidCondition_2 dual transport extend root integralExistsLift_6 c y f s hX hf hs0
    differentiableOnEqExp

end Arithmetic.RegularForms

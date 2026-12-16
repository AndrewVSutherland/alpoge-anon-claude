import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Matrix ExplicitAbelianVarieties

namespace LiftLiftConditionCondition_12

variable {g M : ℕ}

def equivPerm_35 (S : PhaseSurjectiveSurjectivePhaseData g M) : Equiv.Perm (CharZeroDerivationRankGermData g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def equivPerm_50 (σ : Equiv.Perm (CharZeroDerivationRankGermData g M)) (π : Equiv.Perm (EvenCarrier g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin D → Fin n × (Fin g → EvenCarrier g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def univErase_19 (S : PhaseSurjectiveSurjectivePhaseData g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → EvenCarrier g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def univErase_14 (S : PhaseSurjectiveSurjectivePhaseData g M) (q : (Fin g → EvenCarrier g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def phaseUnivErase (S : PhaseSurjectiveSurjectivePhaseData g M) {n D : ℕ} (q : (Fin n → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
    (Fin D → Fin n × (Fin g → EvenCarrier g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, univErase_14 S (q.2 i).2

variable {S : PhaseSurjectiveSurjectivePhaseData g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (EvenCarrier g M)}

theorem diagonalIdentity_17 (h : IteratedPreimageCoordCondition S Ω W κ A) (E : Fin g → CharZeroDerivationRankGermData g M) :
    (of fun i j => prodCexp {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => prodCexp {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem powEqPhase (h : IteratedPreimageCoordCondition S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → EvenCarrier g M) :
    matrixDetSubtype M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * matrixDetSubtype M W (π ∘ E)) ^ 4 := by
  have hW : matrixDetSubtype M W (π ∘ E) = (of fun i j => prodCexp {j} M W 0 (S.map (E i).1)).det := by
    simp only [matrixDetSubtype, matrixDet_5, Function.comp_apply, hπ]
  have mvPowerSeriesPderiv : matrixDetSubtype M Ω E = (of fun i j => prodCexp {j} M Ω 0 (E i).1).det := rfl
  rw [hW, mvPowerSeriesPderiv, diagonalIdentity_17 h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => prodCexp {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem aevalEqUnivErase (h : IteratedPreimageCoordCondition S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → EvenCarrier g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (mvPolynomialInProof_264 Ω q) =
      C (univErase_19 S κ A q) * mvPolynomialInProof_264 W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have hmat : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (prodCexp_4 Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (prodCexp_4 W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, prodCexp_4, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [mvPolynomialInProof_264]
  rw [AlgHom.map_det, hmat, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, univErase_19, map_mul,
    map_prod]
  ring

theorem univEraseIdentity_2 (h : IteratedPreimageCoordCondition S Ω W κ A) (q : (Fin g → EvenCarrier g M) × Fin g) :
    univErase_19 S κ A q ^ 4 = κ ^ (4 * (g + 1)) * univErase_14 S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [univErase_19, univErase_14, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have h8Impl : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h8Impl]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem prodEqPhase (hlinImpl : ∀ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, IsLinearMap ℂ (evalCexp W c)) (h : IteratedPreimageCoordCondition S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → EvenCarrier g M) × Fin g) :
    evalCexp Ω c (∏ i ∈ t, mvPolynomialInProof_264 Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, univErase_19 S κ A (F i)) *
        evalCexp W (S.map c.1, S.map c.2) (∏ i ∈ t, mvPolynomialInProof_264 W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [aevalEqUnivErase h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (hlinImpl _).map_smul, smul_eq_mul]
  ring

theorem powEqEquivPerm_11 (hlinImpl : ∀ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, IsLinearMap ℂ (evalCexp W c)) (h : IteratedPreimageCoordCondition S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
      (Fin D → Fin n × (Fin g → EvenCarrier g M) × Fin g)) :
    evalCexpMvPolynomial Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (phaseUnivErase S q * evalCexpMvPolynomial W (equivPerm_50 (equivPerm_35 S) π n D q)) ^ 4 := by
  have hW : evalCexpMvPolynomial W (equivPerm_50 (equivPerm_35 S) π n D q) = ∏ j, evalCexp W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, mvPolynomialInProof_264 W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, evalCexpMvPolynomial, Finset.prod_congr rfl fun j _ => prodEqPhase hlinImpl h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, univErase_19 S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, univErase_14 S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => univEraseIdentity_2 h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [phaseUnivErase, mul_pow, mul_pow, hA, hB]
  ring

end LiftLiftConditionCondition_12

open LiftLiftConditionCondition_12 in
theorem equivArrowCongr_2 : LiftLiftConditionCondition_12 := by
  intro fieldRangeInProof_4 phaseInProof_12 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := fieldRangeInProof_4 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ mvPowerSeriesPderiv hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.powEqOne]
    · obtain ⟨A, hA⟩ := hT Ω W κ mvPowerSeriesPderiv hW hG
      exact ⟨hA.null, fun E => powEqPhase hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := fieldRangeInProof_4 g M hM h4 T
    refine ⟨S, equivPerm_50 (equivPerm_35 S) π n D, phaseUnivErase S, fun q => ?_, fun Ω W κ mvPowerSeriesPderiv hW hG => ?_⟩
    · simp [phaseUnivErase, univErase_14, mul_pow, ← Finset.prod_pow, S.powEqOne]
    · obtain ⟨A, hA⟩ := hT Ω W κ mvPowerSeriesPderiv hW hG
      exact ⟨hA.null, fun q => powEqEquivPerm_11 (fun c => (phaseInProof_12 g M W c hW).1) hA hπ q⟩

end Arithmetic.AbelianHeights.ThetaNullHeight

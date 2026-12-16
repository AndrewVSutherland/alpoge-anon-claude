module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ToFunAlgebraMap
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CardBound
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FieldEqRange

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace PointConditionCondition_4
variable {G : ℕ → ℕ}

theorem monicEqZero (hframesInProof : SizeCalculus.ModelCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} {ι : Type} [Fintype ι] {z : Option ι → E.K}
    (hz : E.FamImpl g z) (hy : ∀ l, AlgOfSize (G g) E.y (E.y l)) (hτ : Fintype.card E.τ ≤ G g)
    (hρ : AlgOfSize g E.y (z none)⁻¹) (hu0 : z none ≠ 0) (hmem : (z none)⁻¹ ∈ Algebra.adjoin ℚ (Set.range z)) :
    ∃ P : MvPolynomial (Option ι) ℤ, (((2 ^ G (G g)).factorial : ℕ) : E.K) = z none * aeval z P := by
  classical
  set u := z none
  let c : Empty → E.K := fun e => e.elim
  have hc : E.FamImpl g c := ⟨hz.1, by simp, fun e => e.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤ (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K) (x := ⟨u⁻¹, hle hmem⟩)
  obtain ⟨W, hmonImpl, -, hWcImpl, hW⟩ := hframesInProof.valuationLeMul E g Empty (Option ι) c z u⁻¹ hc hz hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hclImpl : ∀ k a, ∃ n : ℤ, (((2 ^ G (G g)).factorial : ℕ) : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have hmemImpl : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact NumberFieldFinrankCondition_48.cNeAlgebraMap hframesInProof hτ hy hmemImpl ((hWcImpl k).2 a)
  choose polynomialInProof_3 coneInProof_46 using fun k => NumberFieldFinrankCondition_48.aevalIdentity_384 (W.coeff k) ((2 ^ G (G g)).factorial) (hclImpl k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, polynomialInProof_3 k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have injRingHom : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel injRingHom]
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from hmonImpl.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, coneInProof_46]
  have htermImpl : ∀ k ∈ Finset.range m, u * ((((2 ^ G (G g)).factorial : ℕ) : E.K) * aeval z (W.coeff k) *
      z none ^ (m - 1 - k)) = (((2 ^ G (G g)).factorial : ℕ) : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have injRingHom : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [injRingHom, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl htermImpl, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

variable (S : UltrafilterTendstoTendstoCharZero) (θ : S.k) (D : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)) (b b' : Fin (S.r + 1))
  (d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)

def valuationEqSubring : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
  X (.inl b) * X (.inr b') * MvPolynomial.map (algebraMap S.k S.E) d₀

def mvPolynomialInProof_669 : applyNonneg S D → MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) S.E
  | none => rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inl _) => C (algebraMap S.k S.E θ)
  | some (.inr (.inl l)) => X (some l)
  | some (.inr (.inr (.inl true))) => X none * X (some (.inr b')) * rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inr (.inr (.inl false))) => X none * X (some (.inl b)) * rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inr (.inr (.inr d))) =>
    X none * X (some (.inl b)) * X (some (.inr b')) * rename some (MvPolynomial.map (algebraMap S.k S.E) d.1)

variable {F : Type} [Field F] [Algebra S.k F] [Algebra S.E F] [IsScalarTower S.k S.E F]

theorem aevalEqPolynomial_8 (x y : Fin (S.r + 1) → F) :
    aeval (Sum.elim x y) (valuationEqSubring S b b' d₀) = x b * y b' * aeval (Sum.elim x y) d₀ := by
  simp [valuationEqSubring, aeval_map_algebraMap]

theorem aevalIdentity_490 (x y : Fin (S.r + 1) → F) (h : x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0)
    (i : applyNonneg S D) : aeval (fun o => o.elim (aeval (Sum.elim x y) (valuationEqSubring S b b' d₀))⁻¹ (Sum.elim x y))
      (mvPolynomialInProof_669 S θ D b b' d₀ i) = rangeEqTop S θ D x y b b' (aeval (Sum.elim x y) d₀) i := by
  rw [aevalEqPolynomial_8]
  have hx : x b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hy : y b' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have ha : aeval (Sum.elim x y) d₀ ≠ 0 := right_ne_zero_of_mul h
  have hc : ∀ (c : F) (d : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
      aeval (fun o => Option.elim o c (Sum.elim x y)) (rename some (MvPolynomial.map (algebraMap S.k S.E) d)) =
        aeval (Sum.elim x y) d := fun c d => by
    rw [aeval_rename, aeval_map_algebraMap]
    rfl
  rcases i with _ | _ | l | (_ | _) | d
  · simp [mvPolynomialInProof_669, rangeEqTop, aeval_rename, aeval_map_algebraMap, Function.comp_def]
  · simp [mvPolynomialInProof_669, rangeEqTop, ← IsScalarTower.algebraMap_apply]
  · simp [mvPolynomialInProof_669, rangeEqTop]
  · simp only [mvPolynomialInProof_669, rangeEqTop, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inl]
    field_simp
  · simp only [mvPolynomialInProof_669, rangeEqTop, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inr]
    field_simp
  · simp only [mvPolynomialInProof_669, rangeEqTop, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inl,
      Sum.elim_inr]
    field_simp

theorem aevalIdentity_370 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {X₀ Y₀ : Fin (S.r + 1) → K} {x y : Fin (S.r + 1) → S.E} (h : MvPolynomialAevalCondition_3 S.E (Sum.elim X₀ Y₀) (Sum.elim x y))
    (hw : x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0) (R : ℕ) (P : MvPolynomial (applyNonneg S D) ℤ)
    (hR : (R : K) = aeval (Sum.elim X₀ Y₀) d₀ * aeval (rangeEqTop S θ D X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) P) :
    (R : S.E) = aeval (Sum.elim x y) d₀ * aeval (rangeEqTop S θ D x y b b' (aeval (Sum.elim x y) d₀)) P := by
  have hw' : aeval (Sum.elim x y) (valuationEqSubring S b b' d₀) ≠ 0 := by rw [aevalEqPolynomial_8]; exact hw
  have hW : X₀ b * Y₀ b' * aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := by
    rw [← aevalEqPolynomial_8]
    exact fun h0 => hw' (h _ h0)
  have h' := h.elimGt_29 (valuationEqSubring S b b' d₀) hw'
  set Q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) S.E := C (R : S.E) -
    mvPolynomialInProof_669 S θ D b b' d₀ none * bind₁ (mvPolynomialInProof_669 S θ D b b' d₀) (MvPolynomial.map (algebraMap ℤ S.E) P)
  have key : ∀ {F : Type} [Field F] [Algebra S.k F] [Algebra S.E F] [IsScalarTower S.k S.E F]
      (x y : Fin (S.r + 1) → F), x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0 →
      aeval (fun o => o.elim (aeval (Sum.elim x y) (valuationEqSubring S b b' d₀))⁻¹ (Sum.elim x y)) Q =
        R - aeval (Sum.elim x y) d₀ * aeval (rangeEqTop S θ D x y b b' (aeval (Sum.elim x y) d₀)) P := by
    intro F _ _ _ _ x y hxy
    have hf : (fun i => aeval (fun o => o.elim (aeval (Sum.elim x y) (valuationEqSubring S b b' d₀))⁻¹ (Sum.elim x y))
        (mvPolynomialInProof_669 S θ D b b' d₀ i)) = rangeEqTop S θ D x y b b' (aeval (Sum.elim x y) d₀) :=
      funext (aevalIdentity_490 S θ D b b' d₀ x y hxy)
    simp only [Q, map_sub, map_mul, aeval_bind₁, aeval_map_algebraMap, map_natCast]
    rw [aevalIdentity_490 S θ D b b' d₀ x y hxy none, hf]
    rfl
  have h0 := h' Q (by rw [key X₀ Y₀ hW, ← hR, sub_self])
  rw [key x y hw] at h0
  exact sub_eq_zero.1 h0

end PointConditionCondition_4
end Corollaries.LogCotangent

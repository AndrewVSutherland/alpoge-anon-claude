import P.NumberFieldHouses.FixedDegreeWittVectors.Chart
import P.NumberFieldHouses.FixedDegreeWittVectors.MulEqCard

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory

namespace WittVectorCondition_8

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem cardInProof_82 {ι : Type} [Fintype ι] (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, FilterAevalIdentityCondition p m K w c (f i)) :
    FilterAevalIdentityCondition p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact cardMembership_10 hL w Finset.univ fun i _ => hf' i

theorem mulEqBlockTriangular {N : ℕ} (hL : PrimeCharPCondition_2) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, OfEquivEquivCondition p K (m + 1) w c (a i k)) (hd : ∀ i, FilterAevalIdentityCondition p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, OfEquivEquivCondition p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have hdetImpl : FilterAevalIdentityCondition p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := cardInProof_82 hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := mulEqCard_2 hL w a h hdetImpl
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem degreeLeTotalDegree {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end WittVectorCondition_8

open WittVectorCondition_8 in
theorem linUnits : WittVectorCondition_8 := by
  intro hL lin traceEqZero p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI hdegImpl
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.addLtCard
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, elimSym_2⟩ := hC.completionIdentityGt
  obtain ⟨-, -, hFEqMvPolynomial⟩ := elimSym_2 f
  obtain ⟨-, hzeroImpl, hfr, -⟩ := hFEqMvPolynomial j
  obtain ⟨⟨-, u', huu', -⟩, ⟨hvImpl, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hHvIdentity : FilterAevalIdentityCondition p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', hvImpl⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, OfEquivEquivCondition p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hspanImpl : ∀ i k, OfEquivEquivCondition p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact gcongrInProof hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (lenInProof hL w (hb (i, k)) (wittVectorSucc hL w hv' (P.σ j k)))
  have hdiag : ∀ i, FilterAevalIdentityCondition p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact haGcongr hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (haHb_2 hL w ((hU j).2 f i) (haMulPow hL w hHvIdentity (P.σ j i)))
  have htriImpl : a.BlockTriangular id := fun i k hki => by
    rw [ha, hzeroImpl (i, k) hki, zero_mul]
  obtain ⟨M, haM, flipCondition_12, hM⟩ := mulEqBlockTriangular hL w a htriImpl hspanImpl hdiag
  have hShapeEqMulPow : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.matrixInProof_75 z j = P.chartImpl z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [ShapeKindData.matrixInProof_75, ShapeKindData.chartImpl, Matrix.mul_apply, ha]
    calc z.x l * P.fieldIdentity z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.fieldIdentity z j l k) := by
          linear_combination (-(z.x l * P.fieldIdentity z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.fieldIdentity z j l k * hShapeEqMulPow (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hchart : P.chartImpl z j f = P.matrixInProof_75 z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := traceEqZero hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.matrixInProof_75 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => flipCondition_12 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 hdegImpl)
  rw [hchart]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (monotoneInProof_3 hL w ?_) key
  exact_mod_cast degreeLeTotalDegree (s := s) (r := r) (by omega) (by omega)

end Arithmetic.FixedDegree

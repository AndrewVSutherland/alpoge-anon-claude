import P.TranscendenceValuations.CurveOrbitPoints.Module
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open FunctionFieldHeights (asIdealEqP PlaceImpl)
def cardDistinct (m : ℕ → ℕ) : Subfield (Germ filterInProof_6 Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in filterInProof_6, c * asIdealEqP AlgebraicClosureCarrier (residueEqZero u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), mulIdentity_94 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (mLeAdd_3 (residueEqZero a n) (residueEqZero b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), addIdentity_170 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (mLeAdd (residueEqZero a n) (residueEqZero b n))]
  one_mem' c := (germEqOne (K := Φ)).mono fun n z => by rw [z, valueEqZero_574]; exact Nat.zero_le _
  zero_mem' c := cardInProof_23.mono fun n z => by rw [z, ← map_zero (algebraMap AlgebraicClosureCarrier Φ), algebraMapEqZero_6]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, filterInProof_28 a] with n x z
    have := mLeAdd_3 (algebraMap AlgebraicClosureCarrier Φ (-1)) (residueEqZero a n)
    rw [algebraMapEqZero_6, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, filterInProof_35 a] with n x z using by rwa [z, placeIdentityPlaceEq]
theorem idealIdentityIffFilter {m : ℕ → ℕ} {u : ℕ → Φ} : idealIdentity Φ u ∈ cardDistinct m ↔ ∀ c, ∀ᶠ n in filterInProof_6, c * asIdealEqP AlgebraicClosureCarrier (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in filterInProof_6, c * asIdealEqP AlgebraicClosureCarrier (residueEqZero (u : Germ filterInProof_6 Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((germIdentity_2 u).mono fun _ h => by rw [h])
theorem uMemCardDistinct {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ filterInProof_6 Φ} (h : ∀ i, w i ∈ cardDistinct m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ cardDistinct m := fun c => by
  have : idealIdentity Φ (∑ i, residueEqZero (w i) * residueEqZero u ^ (i : ℕ)) = idealIdentity Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, idealIdentity Φ (residueEqZero a) = a from germEqA, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), germEqOne (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : residueEqZero (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (FunctionFieldHeights.existsMaxImageUnivLe (k := AlgebraicClosureCarrier) (fun i => residueEqZero (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (FunctionFieldHeights.sumBound_54 _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end ProjectiveDynamics.CurveOrbitUltraproduct.U

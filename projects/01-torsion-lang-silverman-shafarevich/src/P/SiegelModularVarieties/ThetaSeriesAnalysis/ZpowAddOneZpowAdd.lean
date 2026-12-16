import P.SiegelModularVarieties.ThetaSeriesAnalysis.Submodule

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ} {w w' : submoduleInProof_9 g → ℝ} {f f' : submoduleInProof_9 g → ℂ} {n n' a b c : ℤ} {F F' : submoduleInProof_9 g → Pt g} {v : submoduleInProof_9 g}

namespace AlgebraicNumbersCondition

def PrimrecConstCondition (n a b : ℤ) (F : submoduleInProof_9 g → Pt g) : Prop :=
  ∀ i j, matrixInProof_24 (fun v => (nonnegativeInProof g : ℝ) ^ n * ((matrixInProof_43 v i i ^ 2) ^ a * (matrixInProof_43 v j j ^ 2) ^ b)) fun v => F v i j

theorem PrimrecConstCondition.T (h : PrimrecConstCondition n a b F) : PrimrecConstCondition n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : matrixInProof_24 w f) (l : ∀ v ∈ mvPowerSeries g, w v ≤ w' v) : matrixInProof_24 w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : matrixInProof_24 w f) (e : ∀ v ∈ mvPowerSeries g, f v = f' v) : matrixInProof_24 w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : matrixInProof_24 w f) (h' : matrixInProof_24 w' f') : matrixInProof_24 (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : matrixInProof_24 w f) (h' : matrixInProof_24 w' f') : matrixInProof_24 (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : matrixInProof_24 (fun _ : submoduleInProof_9 g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem existsCharZeroIsAlgClosed (h : matrixInProof_24 w f) : matrixInProof_24 w fun v => -f v := fun v hvImpl =>
  ⟨(h v hvImpl).1.neg, (norm_neg _).trans_le (h v hvImpl).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v hvImpl).2.2 Δ⟩
theorem mprInProof {ι : Type} (s : Finset ι) {G : ι → submoduleInProof_9 g → ℂ} (h : ∀ i, matrixInProof_24 w (G i)) :
    matrixInProof_24 (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem PrimrecConstCondition.polynomialIdentity_2 {κ : ℝ} (hκ : κ ≤ nonnegativeInProof g) (h : ∀ i j, matrixInProof_24 (fun v => κ * ((nonnegativeInProof g : ℝ) ^ n * ((matrixInProof_43 v i i ^ 2) ^ a *
    (matrixInProof_43 v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : PrimrecConstCondition n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (nonnegativeBound_4 g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem PrimrecConstCondition.le (h : PrimrecConstCondition n a b F) (l : n + 1 ≤ n' := by norm_num) : PrimrecConstCondition n' a b F :=
  .polynomialIdentity_2 tm (κ := 1) (by linarith [(nonnegativeBound_4 g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem PrimrecConstCondition.add (h : PrimrecConstCondition n a b F) (h' : PrimrecConstCondition n a b F') (l : n + 1 ≤ n' := by norm_num) : PrimrecConstCondition n' a b fun v => F v + F' v :=
  .polynomialIdentity_2 tm (κ := 2) (by linarith [(nonnegativeBound_4 g).2]) (fun i j => mono tm (AlgebraicNumbersCondition.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem PrimrecConstCondition.intermediateFieldGt (h : PrimrecConstCondition n a b F) (h' : PrimrecConstCondition n a b F') (l : n + 1 ≤ n' := by norm_num) : PrimrecConstCondition n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => existsCharZeroIsAlgClosed (h' i j)) l
theorem PrimrecConstCondition.mul {b' m : ℤ} (h : PrimrecConstCondition n a b F) (h' : PrimrecConstCondition n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : PrimrecConstCondition m a c fun v => F v * F' v :=
  .polynomialIdentity_2 tm (nonnegativeBound_4 g).1 (fun i j => mono tm (mprInProof tm Finset.univ fun k => mono tm (AlgebraicNumbersCondition.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((nonnegativeInProof g : ℝ) ^ (n + n') * ((matrixInProof_43 v i i ^ 2) ^ a * (matrixInProof_43 v j j ^ 2) ^ c))) fun v hvImpl => by
      have := (nonnegativeBound_4 g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (matrixPos_8 hvImpl k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem PrimrecConstCondition.up (h : PrimrecConstCondition n a b F) : PrimrecConstCondition (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v hvImpl => by
  have := (nonnegativeBound_4 g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (matrixPos_8 hvImpl j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (matrixPos_8 hvImpl j).2
theorem PrimrecConstCondition.up' (h : PrimrecConstCondition n a b F) : PrimrecConstCondition (n + 2) (a + 1) b F := (h.T.up tm).T

end AlgebraicNumbersCondition
end SiegelOptimalBounds.P

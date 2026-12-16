import P.TranscendenceValuations.NumberFieldDescent.DerivationEqTop
import P.TranscendenceValuations.DescentDegreeBounds.RegAlg
import P.TranscendenceValuations.NumberFieldDescent.SubgroupInProof3Fin
import P.TranscendenceValuations.NumberFieldDescent.DenseSnoc
import P.TranscendenceValuations.NumberFieldDescent.SubmoduleFgSpanIffFgSpanFinset
import P.TranscendenceValuations.AckermannDegreeBounds.PadicIntIffValuation
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveSpace
set_option autoImplicit false

namespace SmallPointsDescentNumberField.Z
open SmallPointsDescent SmallPointsDescent.Z EffectiveElimination EffectiveElimination.C Function Matrix
attribute [local irreducible] iteratedTower
theorem relIndexIdentity {k b c d w m G ω : ℝ} (k1Impl : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (finsuppStrictBound : 0 ≤ w) (hSubringIdentityDistinct : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have mvPolynomialInProof := one_pos.trans_le k1Impl
  have EvalEvalCondition : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg mvPolynomialInProof.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le k1Impl d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left finsuppStrictBound m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 EvalEvalCondition, mul_le_mul a1 a2 (add_nonneg finsuppStrictBound m0.le) (a0.trans a1), mul_nonneg EvalEvalCondition m0.le]
  rw [le_div_iff₀ mvPolynomialInProof, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 hSubringIdentityDistinct]
theorem powIdentity_761 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem powIdentity_516 (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem addNotMemInsert [matrixInProof_40] (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (p3Impl : subIff) (cr : InrInlCondition) (en : SubfieldAddSubmonoidCondition) {M κ δ k G : ℕ} {D : IsSymmSubCondition M κ δ} (o : D.SubringLamCondition k G) (valuationBound : D.PrimrecConstCondition) (a : W (subMembership k) ≤ G)
    (lo : D.SubmoduleCondition 1 (k * (G * matrixInProof_40.ω))) : ∃ g, g.det ≠ 0 ∧ D.SubmoduleCondition g (G * matrixInProof_40.ω / k) := by
  obtain ⟨J, hJImpl⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := hJImpl ▸ powBoundInProof_284 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((xBound_7 J).trans ((xBound_7 _).trans ((xBound_7 _).trans (xBound_7 _)))).trans_eq hu.symm
  have a4Impl := xBound_7 u
  have a0 : u ≤ subMembership k := by
    rw [hu, hJImpl]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (powIdentity_516 W _)).ge.trans (powBoundInProof_284 (cMFieldProperties 2 42 (Le.add Le.ackBound (Le.mul Le.ackBound (Le.subInProof_2 le_rfl)))) le_rfl)
  have ackBound_2 := (monotoneInProof_12 a0).trans a
  have w1Impl := matrixInProof_40.one
  have finsuppStrictBound := one_pos.trans_le w1Impl
  have k2Impl : 1 ≤ k := by have := o.le; have := D.two; omega
  have k1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 k2Impl
  have U1Impl : (1 : ℝ) ≤ k * (G * matrixInProof_40.ω) := one_le_mul_of_one_le_of_one_le k1Impl (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) w1Impl)
  obtain ⟨j, j1Impl, j2Impl, ⟨matrixIdentity_5⟩⟩ := derivationEqTop _ _ _ D _ _ o ((submoduleInProof_47 40 (a2.trans a3)).trans ackBound_2) _ (fun x => W (W (T 95 x))) U1Impl lo
    (fun _ _ h => monotoneInProof_12 (monotoneInProof_12 (unfoldContainsSpecialLinearLe le_rfl h))) fun x => (unfoldContainsSpecialLinearLe (by omega) le_rfl).trans ((xBound_7 _).trans (xBound_7 _))
  replace j2Impl := (j2Impl.trans (ackBound_7 (c := 3) monotoneInProof_12 (fun x => (monotoneInProof_12 (monotoneInProof_12 (submoduleInProof_47 95 (le_refl x)))).trans_eq (powIdentity_761 W x).symm) _ _)).trans hJImpl.ge
  have b1Impl : W (W (W (T 95 j))) ≤ u := hu ▸ monotoneInProof_12 (monotoneInProof_12 (monotoneInProof_12 (submoduleInProof_47 95 j2Impl)))
  have b2Impl := (xBound_7 _).trans (xBound_7 (W (T 95 j)))
  have b3Impl := xBound_7 (W (W (T 95 j)))
  have b4Impl : T 50 j ≤ T 95 j := unfoldContainsSpecialLinearLe (by omega) le_rfl
  have pointSubmoduleLePow := xBound_2 40 k
  have phiInProof := xBound_2 50 j
  have phiInProof_2 : 65536 ≤ T 95 j := containsSpecialLinear _ _
  obtain ⟨mulIdentity_5⟩ := p3Impl _ _ _ D _ _ o _ j _ _ _ pointSubmoduleLePow j1Impl b4Impl le_rfl (by omega) U1Impl lo matrixIdentity_5
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := cMFieldProperties 4 91 (Le.mul Le.ackBound
    ((((Le.subInProof_2 (cardLeMinpoly 91 (pointSubmoduleLePow.trans j1Impl))).mul (Le.subInProof_2 (cardLeMinpoly 91 (pointSubmoduleLePow.trans j1Impl)))).mul ((Le.subInProof_2 (leRflLtPowSelf 91 le_rfl)).mul (Le.subInProof_2 (leRflLtPowSelf 91 le_rfl)))).mul
      (Le.subInProof_2 (unfoldContainsSpecialLinearLe (by omega) j1Impl))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((cMFieldProperties 2 0 ((Le.subInProof_2 (cardLeMinpoly 0 b2Impl)).mul ((Le.subInProof_2 (xBound_2 0 _)).add Le.ackBound)) le_rfl).trans (submoduleInProof_47 _ le_rfl)).trans b1Impl).trans (a4Impl.trans ackBound_2)
  obtain ⟨A, B, Y, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((leRflLtPowSelf 33 (cMFieldProperties 2 0 (((Le.subInProof_2 (cardLeMinpoly (x := u) 0)).add
    (Le.subInProof_2 (cardLeMinpoly 0))).add (Le.subInProof_2 (cardLeMinpoly 0 b1Impl))) le_rfl)).trans ((submoduleInProof_47 33 le_rfl).trans ackBound_2)) (by positivity) mulIdentity_5
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (containsSpecialLinear a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) valuationBound ⟨A, B, Y, y1Impl, y2, hRLeY, maxInProof, fun x h => ⟨(ofRealInv x h).1, fun a z t =>
      ((ofRealInv x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl w1Impl) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (relIndexIdentity k1Impl (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) finsuppStrictBound.le c1 c2)⟩
end SmallPointsDescentNumberField.Z

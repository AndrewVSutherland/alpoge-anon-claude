import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.AckermannDegreeBounds.SrcSuccMul
set_option autoImplicit false

namespace SmallPointsDescent.Z
open EffectiveElimination EffectiveElimination.C Function
attribute [local irreducible] iteratedTower
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem submoduleInProof_47 (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  addBoundLe_2 ((show c + x + 4 ≤ y + 65536 by omega).trans (xBound 9 _))
theorem xBound_7 (x : ℕ) : x ≤ W x := (xBound_2 0 x).trans (submoduleInProof_47 0)
theorem monotoneInProof_12 : Monotone W := fun _ _ h => monotoneNatOfLeSuccAddBoundLe (unfoldContainsSpecialLinearLe le_rfl h) 1
theorem powBoundInProof_284 {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (monotoneInProof_12.iterate a h').trans (monotoneInProof_12.monotone_iterate_of_le_map (xBound_7 y) h)
theorem ackBound_7 (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem mulMemOfReal {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (finsuppStrictBound : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg finsuppStrictBound (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have U0Impl : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 U0Impl, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg U0Impl (show 0 ≤ m by linarith)]
theorem optionEquivLeftSurjective : DetConditionSubIffCondition_2 := fun idealEqLog differentiableAtEqToP logHeightBound derivationEqTop p3Impl cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, hJImpl⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ xBound_2 _ _
  have a2 : k₁ ≤ J := hJImpl ▸ powBoundInProof_284 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ powBoundInProof_284 (a := 0) (b := 4) (by omega) le_rfl
  have a4Impl := xBound_7 u
  obtain ⟨M', D₁, o₁, x₁⟩ := idealEqLog M κ δ D k _ ok (W u) (((leRflLtPowSelf 62 (cMFieldProperties 1 0 ((Le.subInProof_2 (cardLeMinpoly (x := W u) 0)).add (Le.subInProof_2 (xBound_2 0 _)))
    le_rfl)).trans (submoduleInProof_47 62 le_rfl)).trans (by
      rw [hu, hJImpl]
      refine (iterate_add_apply W 6 _ _).ge.trans ((powBoundInProof_284 le_rfl (h₁.trans_le (submoduleInProof_47 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (powBoundInProof_284 (cMFieldProperties 3 103 ((Le.add Le.ackBound (Le.mul Le.ackBound (Le.subInProof_2 (leRflLtPowSelf 103 h₁.le)))).add (Le.mvPolynomialOfNat (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (containsSpecialLinear 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : IsSymmSubCondition M' κ δ), D.SubringLamCondition k₁ (W u) → D.PrimrecConstCondition → ¬ D.SubmoduleCondition 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (logHeightBound _ _ _ D _ _ o).2 u ((leRflLtPowSelf 8 (cMFieldProperties 1 0 ((Le.subInProof_2 (cardLeMinpoly (x := u) 0)).add (Le.subInProof_2 (xBound_2 0 _))) le_rfl)).trans (submoduleInProof_47 8 le_rfl))
    | succ n ih =>
      intro D o valuationBound lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have U0Impl : 0 ≤ U := by linarith
      obtain ⟨j, j1Impl, j2Impl, ⟨matrixIdentity_5⟩⟩ := derivationEqTop _ _ _ D _ _ o (submoduleInProof_47 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => monotoneInProof_12 (monotoneInProof_12 (unfoldContainsSpecialLinearLe le_rfl h))) fun x => (unfoldContainsSpecialLinearLe (by omega) le_rfl).trans ((xBound_7 _).trans (xBound_7 _))
      replace j2Impl := (j2Impl.trans (ackBound_7 (c := 3) monotoneInProof_12 (fun x => monotoneInProof_12 (monotoneInProof_12 (submoduleInProof_47 95 le_rfl))) _ _)).trans hJImpl.ge
      have b1Impl : W (W (W (T 95 j))) ≤ u := hu ▸ monotoneInProof_12 (monotoneInProof_12 (monotoneInProof_12 (submoduleInProof_47 95 j2Impl)))
      have b2Impl := (xBound_7 _).trans (xBound_7 (W (T 95 j)))
      have b3Impl := xBound_7 (W (W (T 95 j)))
      have b4Impl : T 50 j ≤ T 95 j := unfoldContainsSpecialLinearLe (by omega) le_rfl
      have pointSubmoduleLePow := xBound_2 40 k₁
      have phiInProof := xBound_2 50 j
      have phiInProof_2 : 65536 ≤ T 95 j := containsSpecialLinear _ _
      obtain ⟨mulIdentity_5⟩ := p3Impl _ _ _ D _ _ o _ j _ _ _ pointSubmoduleLePow j1Impl b4Impl le_rfl (by omega) (by linarith) lo matrixIdentity_5
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := cMFieldProperties 4 91 (Le.mul Le.ackBound
        (((Le.subInProof_2 (unfoldContainsSpecialLinearLe (by omega) (by omega))).mul ((Le.subInProof_2 (leRflLtPowSelf 91 le_rfl)).mul (Le.subInProof_2 (leRflLtPowSelf 91 le_rfl)))).mul
          (Le.subInProof_2 (unfoldContainsSpecialLinearLe (by omega) j1Impl))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((cMFieldProperties 2 0 ((Le.subInProof_2 (cardLeMinpoly 0 b2Impl)).mul ((Le.subInProof_2 (xBound_2 0 _)).add Le.ackBound)) le_rfl).trans (submoduleInProof_47 _ le_rfl)).trans b1Impl
      have c3Impl := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((leRflLtPowSelf 33 (cMFieldProperties 2 0 (((Le.subInProof_2 (cardLeMinpoly (x := u) 0)).add (Le.subInProof_2 (cardLeMinpoly 0))).add
        (Le.subInProof_2 (cardLeMinpoly 0 b1Impl))) le_rfl)).trans (submoduleInProof_47 33 le_rfl)) (by positivity) mulIdentity_5
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (containsSpecialLinear a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have p3Impl := p 20 (T 50 j)
      have primrecGtPair := p 4 (T 40 k₁)
      have primrecGt := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace differentiableAtEqToP := fun g U => differentiableAtEqToP _ _ _ D _ _ o g U valuationBound (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have mulVecAddMulVecSmul := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 c3Impl p1 p2 p3Impl primrecGtPair primrecGt mulVecAddMulVecSmul en differentiableAtEqToP
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le p3Impl (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 valuationBound c3Impl
      obtain ⟨D', o', hMem_32, lo'⟩ := differentiableAtEqToP g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' hMem_32 fun z hz => (lo' z hz).trans (mulMemOfReal (by positivity) primrecGtPair primrecGt mulVecAddMulVecSmul c1 c2)
  obtain ⟨U, hU⟩ := (logHeightBound _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end SmallPointsDescent.Z

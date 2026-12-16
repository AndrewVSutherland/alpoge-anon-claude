import P.PadicFrobeniusMethod.SenTheory.ComapAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.SenOperators.X
open Matrix Filter Topology
theorem isBoundedAtImInftyGtModularForm {A : Type} [NormedCommRing A] {κ κ' : Type} [Finite κ] [Finite κ'] (M : Matrix κ' κ A) : ∃ c : ℝ, 1 ≤ c ∧ matrixInProof_2 c M := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun i : κ' × κ => ‖M i.1 i.2‖).bddAbove
  exact ⟨max 1 c, le_max_left _ _, fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_right _ _)⟩
variable {p : ℕ} [hp : Fact p.Prime] {S : SubringGenEvalCanData p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem deep (T : S.subalgebraPowerSeries ζ A) {N : Subgroup S.G} (hN : N ∈ S.𝒪) {ε : ℝ} (e : 0 < ε) : ∃ g ∈ N, S.χ g ≠ 1 ∧ 0 < ‖S.z g‖ ∧ ‖S.z g‖ ≤ ε := by
  obtain ⟨η, h0, h⟩ := (T.inlEqMvPolynomial N hN).2.2.2
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (lt_min (lt_min e h0) one_pos) (succStepLt (p := p))
  have n : ‖(p : ℤ_[p]) ^ i‖ = (p : ℝ)⁻¹ ^ i := by rw [norm_pow, PadicInt.norm_p]
  let u : ℤ_[p]ˣ := Units.oneSub ((p : ℤ_[p]) ^ i) (n ▸ hi.trans_le (min_le_right _ _))
  have nu : ‖u.1 - 1‖ = (p : ℝ)⁻¹ ^ i := by rw [← n]; simp [u]
  obtain ⟨g, hg, a⟩ := h u (nu ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le)
  have nz : ‖S.z g‖ = (p : ℝ)⁻¹ ^ i := by rw [← nu, SubringGenEvalCanData.z, a, PadicInt.norm_def]; simp
  have := pow_pos (invPosOutLt (p := p)) i
  refine ⟨g, hg, fun b => ?_, nz ▸ this, nz ▸ (hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le⟩
  rw [← nz, SubringGenEvalCanData.z, b] at this; simp at this
theorem matrixIdentity_1108 {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : S.G → Matrix κ κ ℚ_[p]} {Θ : Matrix κ κ S.Λ} (h : S.MatrixMatrixCondition_2 ρ Θ) :
    ∃ (B B' : Matrix κ κ S.Λ) (U : S.G → Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, 1 ≤ C ∧ B * B' = 1 ∧ B' * B = 1 ∧ ∀ g ∈ N,
      S.up (ρ g) * B.map (S.a g) = B * U g ∧ (∀ k ∈ N, (U g).map (S.a k) = U g) ∧ matrixInProof_2 (C * ‖S.z g‖) (U g - 1) ∧
      matrixInProof_2 (C * ‖S.z g‖ ^ 2) (B * U g * B' - 1 - S.z g • Θ) := by
  obtain ⟨B, B', C, N, hN, e, hB⟩ := h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨a, a1, ha⟩ := isBoundedAtImInftyGtModularForm B
  obtain ⟨b, b1Impl, hb⟩ := isBoundedAtImInftyGtModularForm B'
  obtain ⟨c, c1, hc⟩ := isBoundedAtImInftyGtModularForm Θ
  have m1 : 1 ≤ max C c := c1.trans (le_max_right _ _)
  have prodEqMul : max C c ≤ b * max C c * a := by
    calc _ = 1 * max C c * 1 := by ring
      _ ≤ _ := by gcongr
  refine ⟨B, B', fun g => B' * S.up (ρ g) * B.map (S.a g), b * max C c * a, N, hN, m1.trans prodEqMul, e, e', fun g hg => ?_⟩
  have x : S.up (ρ g) * B.map (S.a g) = B * (B' * S.up (ρ g) * B.map (S.a g)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.one_mul]
  have z0 := norm_nonneg (S.z g)
  have z1Impl := (normIdentity_30 S g).2
  have y := mono (hB g hg).2 (mul_le_mul_of_nonneg_right (le_max_left C c) (by positivity))
  refine ⟨x, fun k hk => by ext i j; exact (hB g hg).1 i j k hk, ?_, ?_⟩
  · have := add (mono y (s := max C c * ‖S.z g‖) (by gcongr; nlinarith))
      (mono (coeSmulMapSmulEq (le_refl ‖S.z g‖) hc) (by rw [mul_comm]; gcongr; exact le_max_right _ _))
    have := mul (by positivity) (by positivity) (mul (by positivity) (by positivity) hb this) ha
    rw [sub_add_cancel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e', Matrix.mul_assoc, Matrix.mul_assoc, e',
      Matrix.mul_one, ← Matrix.mul_assoc] at this
    exact mono this (le_of_eq (by ring))
  · rw [← x]; exact mono y (by gcongr)
theorem contDiffAtEqFderiv_2 : KerConditionCondition := by
  rintro H p _ S ζ A c T κ _ _ ρ κ' _ _ ρ' L Θ carrierInProof h h' ⟨N₀, h₀, hL⟩
  obtain ⟨B, B', U, C, N₁, h₁, C1, e, e', hB⟩ := matrixIdentity_1108 h
  obtain ⟨D, D', V, E, N₂, h₂, E1Impl, f, f', hD⟩ := matrixIdentity_1108 h'
  obtain ⟨N₃, h₃, l₃⟩ := (T.inlEqMvPolynomial N₁ h₁).2.2.1 N₂ h₂
  obtain ⟨N, hN, l⟩ := (T.inlEqMvPolynomial N₃ h₃).2.2.1 N₀ h₀
  have n1 : N ≤ N₁ := (l.trans inf_le_left).trans (l₃.trans inf_le_left)
  have n2Impl : N ≤ N₂ := (l.trans inf_le_left).trans (l₃.trans inf_le_right)
  obtain ⟨N', hN', l', t⟩ := H p S ζ A c T N hN
  set M := D' * S.up L * B with hM
  have k1Impl : ∀ g ∈ N, V g * M.map (S.a g) = M * U g := fun g hg => by
    have a : V g = D' * (S.up (ρ' g) * D.map (S.a g)) := by
      rw [(hD g (n2Impl hg)).1, ← Matrix.mul_assoc, f', Matrix.one_mul]
    have b : D.map (S.a g) * D'.map (S.a g) = 1 := by rw [← endMulApply, f, matrixEqOne_37]
    have d : S.up (ρ' g) * S.up L = S.up L * S.up (ρ g) := by rw [← mulIdentity_140, ← mulIdentity_140, hL g (l hg).2]
    calc _ = D' * (S.up (ρ' g) * (D.map (S.a g) * D'.map (S.a g)) * S.up L) * B.map (S.a g) := by
          simp only [a, hM, endMulApply, mapMatrixIdentity_4, Matrix.mul_assoc]
      _ = _ := by rw [b, Matrix.mul_one, d]; simp only [hM, Matrix.mul_assoc, (hB g (n1 hg)).1]
  have k2Impl : ∀ g ∈ N ⊓ S.χ.ker, U g = 1 ∧ V g = 1 := fun g hg => by
    have z : ‖S.z g‖ = 0 := by have : S.χ g = 1 := hg.2; simp [SubringGenEvalCanData.z, this]
    exact ⟨sub_eq_zero.1 (detEqZero fun ε e => mono (hB g (n1 hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le)),
      sub_eq_zero.1 (detEqZero fun ε e => mono (hD g (n2Impl hg.1)).2.2.1 (by rw [z, mul_zero]; exact e.le))⟩
  have p1 : (1 : ℝ) ≤ p ^ 5 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
  have nN := (T.inlEqMvPolynomial N hN).1
  obtain ⟨a, a1, ha⟩ := isBoundedAtImInftyGtModularForm (S.up L)
  have main : ∀ γ ∈ N', S.χ γ ≠ 1 → ‖S.z γ‖ ≤ 1 / (2 * p ^ 5 * (C + E)) → M.map (S.a γ) = M := fun γ hγ c1 smImpl => by
    have hIBInProof := l' hγ
    choose! x0 y hy hx hxy _ ny using fun x hx => (t γ hγ c1 x hx).1
    let subgroupRingAut : Matrix κ' κ S.Λ → Prop := fun X => ∀ g ∈ N ⊓ S.χ.ker, X.map (S.a g) = X
    have fx : ∀ X, subgroupRingAut X → ∀ i j, S.subgroupRingAut (N ⊓ S.χ.ker) (X i j) := fun X h i j g hg => congrFun (congrFun (h g hg) i) j
    have fγ : ∀ X, subgroupRingAut X → subgroupRingAut (X.map (S.a γ)) := fun X h g hg => by
      have : γ⁻¹ * g * γ ∈ N ⊓ S.χ.ker := by simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem g hg γ⁻¹
      conv_rhs => rw [← h _ this]
      rw [mulIdentity_360, mulIdentity_360]; congr 3; group
    have ptsImage : subgroupRingAut M := fun g hg => by simpa [k2Impl g hg] using k1Impl g hg.1
    obtain ⟨u1, primrecGtUnpair, wittVector, -⟩ := hB γ (n1 hIBInProof)
    obtain ⟨v1, v2, v3, -⟩ := hD γ (n2Impl hIBInProof)
    have z0 := norm_nonneg (S.z γ)
    have hq : p ^ 5 * ((C + E) * ‖S.z γ‖) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at smImpl; nlinarith
    obtain ⟨d, d1, hd⟩ := isBoundedAtImInftyGtModularForm M
    have key : ∀ n : ℕ, ∃ Y, subgroupRingAut Y ∧ (M - Y).map (S.a γ) = M - Y ∧ matrixInProof_2 (d * (1 / 2) ^ n) Y := fun n => by
      induction n with
      | zero => exact ⟨M, ptsImage, by ext i j; simp, by simpa using hd⟩
      | succ n ih =>
        obtain ⟨Y, y1Impl, y2, hRLeY⟩ := ih
        set R := Y * (U γ - 1) - (V γ - 1) * Y.map (S.a γ) with hR
        have submoduleZMod_10 : subgroupRingAut R := fun g hg => by
          simp only [hR, linearMapSubApply, endMulApply, matrixEqOne_37, primrecGtUnpair g (n1 hg.1), v2 g (n2Impl hg.1), y1Impl g hg, fγ Y y1Impl g hg]
        have nR : matrixInProof_2 (d * (1 / 2) ^ n * ((C + E) * ‖S.z γ‖)) R :=
          intermediateFieldGt (mul (by positivity) (by positivity) hRLeY (mono wittVector (by gcongr; linarith)))
            (by rw [mul_comm]; exact mul (by positivity) (by positivity) (mono v3 (by gcongr; linarith)) (matrixInProof_499 T γ hRLeY))
        have submoduleZMod_11 : subgroupRingAut (R.map y) := fun g hg => by ext i j; exact hy _ (fx R submoduleZMod_10 i j) g hg
        have inrGt : R = R.map x0 + ((R.map y).map (S.a γ) - R.map y) := by ext i j; exact hxy _ (fx R submoduleZMod_10 i j)
        have xR : (R.map x0).map (S.a γ) = R.map x0 := by ext i j; exact hx _ (fx R submoduleZMod_10 i j)
        refine ⟨R.map y, submoduleZMod_11, ?_, fun i j => (ny _ (fx R submoduleZMod_10 i j)).trans ?_⟩
        · have w : (M - R.map y).map (S.a γ) - (M - R.map y) = (M - Y) * U γ - V γ * (M - Y) + R.map x0 := by
            have g1 : M.map (S.a γ) = M - Y + Y.map (S.a γ) := by rw [← y2, linearMapSubApply, sub_add_cancel]
            have g2 := k1Impl γ hIBInProof
            have continuousLinearMapInProof : R.map x0 = R - ((R.map y).map (S.a γ) - R.map y) := eq_sub_of_add_eq inrGt.symm
            rw [g1, Matrix.mul_add] at g2
            rw [linearMapSubApply, g1, continuousLinearMapInProof, Matrix.sub_mul M, ← g2]
            generalize (R.map y).map (S.a γ) = Z
            generalize R.map y = Z'
            rw [hR, Matrix.mul_sub Y, Matrix.sub_mul (V γ), Matrix.mul_one, Matrix.one_mul]
            abel
          have w' : ((M - R.map y).map (S.a γ) - (M - R.map y)).map (S.a γ) = (M - R.map y).map (S.a γ) - (M - R.map y) := by
            rw [w, Matrix.map_add _ (map_add _), xR, linearMapSubApply, endMulApply, endMulApply, y2, primrecGtUnpair γ (n1 hIBInProof), v2 γ (n2Impl hIBInProof)]
          ext i j
          refine (t γ hγ c1 _ (fx (M - R.map y) (fun g hg => by rw [linearMapSubApply, ptsImage g hg, submoduleZMod_11 g hg]) i j)).2.1 ?_
          exact congrFun (congrFun w' i) j
        · refine (mul_le_mul_of_nonneg_left (nR i j) (by positivity)).trans ?_
          rw [mul_left_comm, pow_succ (1 / 2 : ℝ), ← mul_assoc d]; gcongr
    refine sub_eq_zero.1 (detEqZero fun ε e => ?_)
    obtain ⟨n, hn⟩ := ((aMemIntermediateField (C := d) (q := 1 / 2) (by norm_num) (by norm_num)).eventually (ge_mem_nhds e)).exists
    obtain ⟨Y, -, y2, hRLeY⟩ := key n
    have : M.map (S.a γ) - M = Y.map (S.a γ) - Y := by rw [linearMapSubApply] at y2; rw [sub_eq_iff_eq_add.1 y2]; abel
    rw [this]; exact mono (intermediateFieldGt (matrixInProof_499 T γ hRLeY) hRLeY) hn
  refine sub_eq_zero.1 (detEqZero fun ε e0 => ?_)
  obtain ⟨γ, hγ, c1, z0, smImpl⟩ := deep T hN' (ε := min (1 / (2 * p ^ 5 * (C + E))) (ε / (a * (C + E)))) (by positivity)
  have g := k1Impl γ (l' hγ)
  rw [main γ hγ c1 (smImpl.trans (min_le_left _ _))] at g
  have g' : D * V γ * D' * S.up L = S.up L * (B * U γ * B') := by
    calc _ = D * (V γ * M) * B' := by simp only [hM, Matrix.mul_assoc, e, Matrix.mul_one]
      _ = D * D' * S.up L * (B * U γ * B') := by rw [g]; simp only [hM, Matrix.mul_assoc]
      _ = _ := by rw [f, Matrix.one_mul]
  have instMaxInProof_2 : S.z γ ≠ 0 := norm_pos_iff.1 z0
  have w : S.up L * Θ - carrierInProof * S.up L = (S.z γ)⁻¹ • ((D * V γ * D' - 1 - S.z γ • carrierInProof) * S.up L -
      S.up L * (B * U γ * B' - 1 - S.z γ • Θ)) := by
    rw [eq_inv_smul_iff₀ instMaxInProof_2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, g', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  rw [w]
  refine mono (coeSmulMapSmulEq (norm_inv _).le (r := a * ((C + E) * ‖S.z γ‖ ^ 2)) (intermediateFieldGt ?_ ?_)) ?_
  · rw [mul_comm]
    exact mul (by positivity) (by positivity) (mono (hD γ (n2Impl (l' hγ))).2.2.2 (by gcongr; linarith)) ha
  · exact mul (by positivity) (by positivity) ha (mono (hB γ (n1 (l' hγ))).2.2.2 (by gcongr; linarith))
  · have := (le_div_iff₀ (by positivity)).1 (smImpl.trans (min_le_right _ _))
    calc _ = ‖S.z γ‖ * (a * (C + E)) := by field_simp
      _ ≤ ε := this
end PureShimura.SenOperators.X

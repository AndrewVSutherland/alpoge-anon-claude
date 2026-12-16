import P.PureShimuraVarieties.GaloisActionOnPoints.CenterInvariant
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G
open Matrix Complex Filter Topology Metric
open PureShimura.L
theorem powEqRange (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) (aut : N.SubfieldCountableCondition) (cone : BasisAevalIdentityCondition) : SubringExtCastGtCondition := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, coeffReverse, h1, h2, h3⟩ := centerInvariant hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := oneBound_214 (W.map (Int.castRingHom ℝ))
  obtain ⟨a, ha1Impl, ha⟩ := oneBound_214 g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → HFCondition (fun S : ℝ => S) fun _ => t := HFCondition.const
  have pβ : ∀ f : ℝ → ℝ, HFCondition (fun S => S) f → HFCondition (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.detNeTrace))).mul
      ((k hC).mul HFCondition.idImpl)).pow _)
  have morMvPolynomialGt : HFCondition (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (HFCondition.idImpl.pow c)
  have hCastNonnegIdentity_41 : HFCondition (fun S => S) Λ := morMvPolynomialGt.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have completionInProof_5 : HFCondition (fun S => S) Z := ((HFCondition.idImpl.pow 2).mul morMvPolynomialGt).detNeTrace.mul (pβ _ ((k hC).mul ((HFCondition.idImpl.pow 2).mul hCastNonnegIdentity_41)))
  obtain ⟨C₂, c₂, hC₂, hZImpl⟩ := ((k zero_le_three).mul completionInProof_5.detNeTrace).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, hZ0⟩ := completionInProof_5
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := hCastNonnegIdentity_41
  have main : ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.castGt (g * adjoinEqA D γ) y‖ ^ 2 * Λ S ∧
      (‖D.castGt (g * adjoinEqA D γ) y‖ ≤ S → MvPolynomialCardCondition_2 ((W * matrixZMod (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, residueEqZero, rk, aevalIff_2, hk, hq, hR, e1, e2, e3Impl⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have logHeightBound : ∀ m u, StarCastGtCondition D m → ‖m *ᵥ D.y₀‖ ≤ u → MvPolynomialCardCondition_2 (W.map (Int.castRingHom ℝ) * matrixZMod (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u zMod_10 hu => hw.mul ((ha.mul (B := m) fun i j => (hb m zMod_10 i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q aevalIff_2 i j).2.trans (by rw [hq]; gcongr)).matrixZMod
    have l1 := oneLeCard_2 hd _ (fun u v e => coeffReverse (by
      have := congrArg (· ᵥ* matrixZMod (Fin N) (idealIdentity ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, aevalIdentity_31, vecMul_vecMul, Matrix.mul_assoc, ← matrixZModIdentity_3] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * idealIdentity ℂ γ⁻¹ = 1 from (idealIdentityIdentity γ).1, matrixZModEqOne_2, Matrix.mul_one] at this)) hR
      (logHeightBound k _ rk (by rw [hk])) e2
    obtain ⟨y1Impl, -, -, maxInProof, -⟩ := hg y hy
    obtain ⟨p1, p2, p3Impl, -⟩ := hg _ (residueEqZero.2 _ ho)
    have hG : 1 ≤ C * S ^ c * cardEqT D y := maxInProof.trans (by gcongr)
    have hG0Impl : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have hValueNonneg_23 := (hΛ S hS1).1
    have hj := norm_nonneg (D.castGt (g * adjoinEqA D γ) y)
    generalize ‖D.castGt (g * adjoinEqA D γ) y‖ = j at *
    have l2Impl : 1 ≤ j ^ 2 * cardEqT D (p *ᵥ D.y₀) * Λ S := by
      rw [e3Impl]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨l2Impl.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) hValueNonneg_23), fun hjSImpl i l => ?_⟩
    have expLeNorm : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * cardEqT D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * cardEqT D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [e3Impl]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj hjSImpl 2) p2 p1.le (sq_nonneg _)) hG0Impl
        _ = _ := by rw [mul_one]
    have logLeMul : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * cardEqT D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) l2Impl
        _ = ‖p *ᵥ D.y₀‖ * cardEqT D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul p3Impl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj hjSImpl 2) hValueNonneg_23) (mul_nonneg (sq_nonneg _) hValueNonneg_23) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, expLeNorm]) (logHeightBound p _ residueEqZero logLeMul i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hG0Impl))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, f3Impl⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ f3Impl two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((finrankLeNcard s (fun φ => W * matrixZMod (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (hZ0 _ hS).1)
      fun φ hφ i l => ?_).trans (hZImpl _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end PureShimura.AutomorphicForms.G

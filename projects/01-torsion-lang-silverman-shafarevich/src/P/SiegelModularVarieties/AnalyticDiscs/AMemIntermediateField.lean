import P.SiegelModularVarieties.AnalyticDiscs.UniqCondition
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem symEqArithmeticAction_3 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (γ : submoduleAddSubmonoid g) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) : sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (j2Impl g).2.2.2 γ v hvImpl
  rw [← fromBlocks_toBlocks (castMatrix ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem continuousSym_2 : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem lamInProof_54 {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : ArithmeticSubmoduleMatrixCondition K c lam) (hc : c ≤ c') : ArithmeticSubmoduleMatrixCondition K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem symInProof_3 {τ : Pt g} {Y Y' : ℝ} (h : MatrixDerivationCondition τ Y) (hY : Y ≤ Y') : MatrixDerivationCondition τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem existsMulIdentityExp {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → p i l)
    (h' : ∀ i, ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → p' i l) :
    ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b b1Impl b2Impl b3Impl using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (b1Impl i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (b2Impl i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), b3Impl i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem aMemIntermediateField : UniqCondition := by
  intro j2Impl _ submoduleCondition_4 wittVector_7 valuationLtPow g c₀ d _
  obtain ⟨c1, h1⟩ := submoduleCondition_4 g c₀
  obtain ⟨c2, h2⟩ := wittVector_7 g c₀
  obtain ⟨c3Impl, h3⟩ := valuationLtPow g c₀
  refine ⟨(c1 + 2) * (c2 + c3Impl) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe => ?_⟩
  obtain ⟨r, y, n, β, mapsToIdentity, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe
  refine ⟨r, y, n, β, mapsToIdentity, T, hP, fun s hs 𝔥 N v K κ b1Impl b2Impl b3Impl => ?_⟩
  by_cases hsmImpl : MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) (X ^ ((c1 + 2) * (c2 + c3Impl) + 2))
  · exact Or.inl hsmImpl
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1Impl : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + c3Impl, ¬ MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hsmImpl (symInProof_3 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1Impl (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1Impl (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + c3Impl, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3Impl))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hW1Impl) hc))
  have hN := b3Impl.trans (Real.exp_le_exp.2 hXY)
  have honeImpl : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3Impl))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((existsMulIdentityExp (B := (X + K) ^ ((c1 + 2) * (c2 + c3Impl))) _ _ (fun i => ?_) fun i => ?_).imp
    fun mulIdentity h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧ subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 (κ i) b)
    swap
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ h => absurd h hb⟩
    by_cases hNeInProof : symSubmatrix true s.2.1 = submoduleInProof_13 (κ i) (symSubmatrix false s.2.1)
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ _ h => absurd hNeInProof h⟩
    obtain ⟨b, l1, l2Impl⟩ := hb
    have hk := symEqArithmeticAction_3 j2Impl (κ i) l1.1
    obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := (h2 Γ ρ (asIdealLeFinrank S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1Impl b2Impl hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (symSubmatrix j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuousSym_2.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuousSym_2.tendsto _).comp l2Impl.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.colIdentity i).2 (t * I) (by simpa [HsInProof] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ l2Impl)
      fun h => hNeInProof (((j2Impl g).2.1 _).1.symm.trans (congrArg isTranscendenceBasisEqTrdeg h))).resolve_left (hno _ (by omega))
    exact ⟨mulIdentity, n1, n2Impl.trans (hB _ (by omega)), fun l hl hd _ _ v' => lamInProof_54 (toNNRealSubmodule l hl hd v') (by nlinarith)⟩
  · by_cases hNeInProof : ρ false (T i) = 1
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ h => absurd hNeInProof h⟩
    obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := (h3 Γ ρ (asIdealLeFinrank S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1Impl b2Impl hN (hE i false).1
      hNeInProof (hP.aevalIdentity i false).1 (hP.aevalIdentity i false).2).resolve_left (hno _ (by omega))
    exact ⟨mulIdentity, n1, n2Impl.trans (hB _ (by omega)), fun l hl hd _ => lamInProof_54 (toNNRealSubmodule l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + c3Impl)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + c3Impl))) := by gcongr <;> linarith
      _ = _ := by ring

end SiegelModularVarieties.GaloisOrbitLemmas

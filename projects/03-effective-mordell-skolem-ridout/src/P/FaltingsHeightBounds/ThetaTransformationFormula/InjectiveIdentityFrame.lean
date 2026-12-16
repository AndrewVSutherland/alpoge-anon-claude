module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem unfoldEqInProof_40 {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) (c' : CharZeroDerivationRankGermData g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    expInProof N τ c' = expInProof M τ c := by
  unfold expInProof expInProof_2
  simp only [h1, h2]

private theorem injectiveIdentity_15 (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g N, Function.Injective ι ∧
      ∀ τ c, expInProof N τ (ι c) = expInProof M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => unfoldEqInProof_40 τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine unfoldEqInProof_40 τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem finsuppIdentity_6 {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem mvPolynomialRename {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsuppIdentity_6 w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem unfoldCompApplyEq_3 {M N : ℕ} (ι : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g N)
    (hι : ∀ τ c, expInProof N τ (ι c) = expInProof M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    genFinsuppMembership N τ (ι ∘ f) = genFinsuppMembership M τ f := by
  unfold genFinsuppMembership derivExp
  simp only [Function.comp_apply, hι]

private def mvPolynomialFrame_6 {N : ℕ} (σ : CharZeroDerivationRankGermData g N ≃ CharZeroDerivationRankGermData g N)
    (ζ : CharZeroDerivationRankGermData g N → ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem aevalIdentity_746 {N : ℕ} (σ : CharZeroDerivationRankGermData g N ≃ CharZeroDerivationRankGermData g N)
    (ζ : CharZeroDerivationRankGermData g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ) :
    aeval (frameInProof_23 N τ) (mvPolynomialFrame_6 σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * expInProof N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * genFinsuppMembership N τ (fun s => σ (f s)))) G := by
  unfold mvPolynomialFrame_6
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [frameInProof_23]

private theorem mvPolynomialLePow_24 (hF : MvPolynomialFrameCondition_4) (hC : LeReflCardCondition)
    (hV : MvPolynomialFrameCondition_5) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (frameInProof_22 g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}) =>
        aeval (frameInProof_23 N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, hRootsOfUnity_2, hRootsOfUnity, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨Cc, hCc⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (CharZeroDerivationRankGermData g N) ×
    (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|Cc| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, hRootsIdentity⟩ := hCc (k * Y) (by positivity)
  let sub : (Equiv.Perm (CharZeroDerivationRankGermData g N) ×
      (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (CharZeroDerivationRankGermData g N ⊕ Frame g N) ℂ :=
    fun q => mvPolynomialFrame_6 q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (CharZeroDerivationRankGermData g N) ×
      (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (CharZeroDerivationRankGermData g N) ×
      (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |Cc * (k * Y) + 1| ≤ (|Cc| * Y + 1) * k := by
      calc |Cc * (k * Y) + 1| ≤ |Cc * (k * Y)| + |1| := abs_add_le _ _
        _ = |Cc| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|Cc| * Y + 1) * k := by nlinarith [abs_nonneg Cc]
    have h2 : (S.card : ℝ) ≤
        (|Cc| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (Cc * (k * Y) + 1) ^ (g * (g + 1) / 2) := hRootsIdentity
        _ ≤ |Cc * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|Cc| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (CharZeroDerivationRankGermData g N) ×
        (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|Cc| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|Cc| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set EvalEvalCondition := Fintype.linearCombination ℂ G c with linearCombinationInProof_4
  have hG0Impl : EvalEvalCondition.IsWeightedHomogeneous (frameInProof_22 g N) k := by
    rw [linearCombinationInProof_4, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have hkerImpl : ∀ q T (hT : T ∈ S), Φ (sub q EvalEvalCondition) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have hvan := hρ k EvalEvalCondition hk hG0Impl (fun σ ζ hζ => by
    let q : Equiv.Perm (CharZeroDerivationRankGermData g N) ×
        (CharZeroDerivationRankGermData g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q EvalEvalCondition), fun T hT => ⟨hRootsOfUnity_2 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra htrImpl
      push Not at htrImpl
      refine hT (hkerImpl q T (hS T (hRootsOfUnity_2 _ _ hT) ?_))
      calc (leReflInProof T : ℝ) ≤ ρ * k := htrImpl.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := hRootsOfUnity (sub q EvalEvalCondition) τ hτ
      simp only [sub, aevalIdentity_746, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := hvan τ.1 τ.2
  rw [linearCombinationInProof_4, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem injectiveIdentityFrame : ArithmeticAbelianHeightsCondition_247 := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := injectiveIdentity_15 g M
  obtain ⟨K, hK⟩ := mvPolynomialLePow_24 hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : CharZeroDerivationRankGermData g M ⊕ Frame g M → CharZeroDerivationRankGermData g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have hvalImpl : ∀ τ, frameInProof_23 N τ ∘ e = frameInProof_23 M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, frameInProof_23, hθ]
    · simp [e, frameInProof_23, unfoldCompApplyEq_3 ι hθ]
  have hw : ∀ x, frameInProof_22 g N (e x) = frameInProof_22 g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => mvPolynomialRename e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, hvalImpl])
  simpa [Fintype.card_coe] using h

end Arithmetic.AbelianHeights

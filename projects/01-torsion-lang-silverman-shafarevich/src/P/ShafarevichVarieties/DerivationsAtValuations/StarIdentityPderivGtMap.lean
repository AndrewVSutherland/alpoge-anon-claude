import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.MatrixIdentity
import P.ShafarevichVarieties.DerivationsAtValuations.ContinuousAtPiContinuousAt
import P.ShafarevichVarieties.ModuliHyperbolicity.ValueNonnegFieldIdentity
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties
open MultilinearMapInnerProductSpaceTheory

theorem starIdentityPderivGtMap : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ProjectiveVarietiesCondition_12 → ArithmeticAbelianHeightsCondition_5 → ContinuousAtCondition → IsAlgClosedCharZeroCondition := by
  intro _ starIdentity_2 sl dp co pderivGt E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' _ _ u u' θ ϑ ν G G' P B c S valuationLePow
  classical
  have gp := SmoothHypersurfaces.Hodge.valueNonnegFieldIdentity
  have sh : ∀ U Φ, IsOpenDifferentiableOnCondition τ U Φ → ChartMvPolynomialChartAtSourceData U (fun w => toAffinePoint (Φ w : A →+* ℂ) G) (fun w => toAffinePoint (Φ w : A →+* ℂ) G')
      (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) ∧ ∀ w ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ),
      valuationBound_10 ϑ (fun w => toAffinePoint (Φ w : A →+* ℂ) G') (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) w v = powGt_2 ϑ δ G' P (Φ w) v := fun U Φ h =>
    (fderivIdentity_2 co S h.1 h.2.1).imp_right fun e w m j v => e δ w j v v fun i x =>
      (sl ℂ E p _ A τ δ₀ δ y hb hr hδ U Φ h).1 w m x (v i)
  have ex : ∃ j, ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), powGt_2 ϑ δ G' P φ v = 0 := ⟨σ.r * σ.n, fun φ v => by
    obtain ⟨B', c', B1Impl, h⟩ := starIdentity_2 ℂ E p _ A τ δ₀ δ y hb hr hδ
    have R1Impl : 1 ≤ 1 + ‖fun i => φ (y i)‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨Φ, h1, h2, -⟩ := h φ _ R1Impl fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)
    have m := Metric.mem_ball_self (x := fun i => φ (τ i)) (ε := (B' * (1 + ‖fun i => φ (y i)‖) ^ c')⁻¹) (by positivity)
    have e := (sh _ Φ h1).2 _ m _ v
    rw [h2] at e
    exact e.symm.trans (S.iter.nil p _ _ _ _ (sh _ Φ h1).1 _ m v)⟩
  obtain ⟨j, last, nz⟩ : ∃ j, (∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), powGt_2 ϑ δ G' P φ v = 0) ∧
      ¬ ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin j → Fin p → ℂ), powGt_2 ϑ δ G' P φ v = 0 := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    have h2 := fun r => Nat.find_min ex (m := r)
    generalize Nat.find ex = r at h2
    rcases r with _ | r
    · obtain ⟨φ, -⟩ := (dp ℂ E p _ A τ δ₀ δ y hb hr hδ 1 one_ne_zero).1
      exact fun h => MultilinearMapInnerProductSpaceTheory.evalIffFilter co S δ φ (h φ _)
    · exact h2 r r.lt_succ_self
  obtain ⟨x, hx⟩ : ∃ x : (A →ₐ[ℂ] ℂ) → (Fin j → Fin p) → ProjectiveVarietiesCarrier, ∀ φ I, x φ I = powGt_2 ϑ δ G' P φ fun i => Pi.single (I i) 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ρ, I₀, ackBound_4, ⟨φ₀, l₀⟩, sp⟩ := uNeFinrank x (by
    by_contra! h
    refine nz fun φ v => ?_
    rw [← matrixIdentityIdentity_13, MultilinearMapInnerProductSpaceTheory.powerSeriesExpand]
    exact Finset.sum_eq_zero fun I _ => by rw [matrixIdentityIdentity_13, ← hx, h, smul_zero])
  obtain ⟨W, hW⟩ : ∃ W : (A →ₐ[ℂ] ℂ) → ℝ, ∀ φ, W φ = matrixGram fun a => x φ (I₀ a) := ⟨_, fun _ => rfl⟩
  have polynomialEqMvPolynomial : ∀ φ I, ∃ c : Fin ρ → ℂ, 0 < W φ → ∑ a, c a • x φ (I₀ a) = x φ I := fun φ I => by
    by_cases h : 0 < W φ
    · exact (sp φ ((gp _ _ _).1.1 (hW φ ▸ h)) I).imp fun _ h _ => h
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C hC using polynomialEqMvPolynomial
  have submoduleInProof_24 : ∀ φ, 0 ≤ W φ := fun φ => hW φ ▸ (gp _ _ _).2.1
  have key := fun K : Fin ρ × Fin j → Fin p => pderivGt E p _ A τ δ₀ δ y hb hr hδ W
    (fun φ => (Matrix.of fun a => C φ fun i => K (a, i)).det) (2 * (B ^ (j + 1)) ^ (2 * ρ)) (c * (j + 1) * (2 * ρ))
    ⟨φ₀, hW φ₀ ▸ (gp _ _ _).1.2 l₀⟩ (fun φ R R1Impl hR => ⟨submoduleInProof_24 φ, by
      have b : ∀ I : Fin ρ → Fin j → Fin p, matrixGram (fun a => x φ (I a)) ≤ (B ^ (j + 1)) ^ (2 * ρ) * R ^ (c * (j + 1) * (2 * ρ)) :=
        fun I => (gp _ _ _).2.2.1.trans ((Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) fun a _ => pow_le_pow_left₀
          (norm_nonneg _) ((congrArg norm (hx φ (I a))).trans_le (valuationLePow φ R j (I a) R1Impl hR)) 2).trans_eq (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring))
      have b0Impl := b I₀
      rw [← hW] at b0Impl
      rcases (submoduleInProof_24 φ).eq_or_lt with z | z
      · rw [← z] at b0Impl ⊢
        rw [mul_zero, mul_assoc]
        positivity
      · have b1Impl := b fun a i => K (a, i)
        have e := (gp _ _ fun a => x φ (I₀ a)).2.2.2.1 (Matrix.of fun a => C φ fun i => K (a, i))
        simp only [of_apply, hC φ _ z, ← hW] at e
        rw [add_mul, ← e]
        linarith⟩) (fun U Φ hs w m => by
      obtain ⟨comapIffValuation, e⟩ := sh U Φ hs
      obtain ⟨n, T, addBound_2, inj, differentiableAtGtTop⟩ := S.iter.differentiableAtGtTop p _ _ _ _ comapIffValuation w m
      choose η hJTranspose eη using fun I : Fin j → Fin p => differentiableAtGtTop j fun i => Pi.single (I i) 1
      have e1 : ∀ᶠ w' in 𝓝 w, ∀ I, x (Φ w') I = T w' (η I w') := by
        filter_upwards [eventually_all.2 eη, hs.1.mem_nhds m] with w' a b I
        rw [hx, ← e w' b, a]
      have e2 : ∀ᶠ w' in 𝓝 w, matrixGram (fun a => T w' (η (I₀ a) w')) = W (Φ w') := e1.mono fun w' a => by
        simp only [hW, a]
      have c1 : ContinuousAt (fun w' => W (Φ w')) w := (continuousAtGt addBound_2 fun a => (hJTranspose (I₀ a)).continuousAt).congr e2
      refine ⟨c1, fun z => (evalBoundInProof addBound_2 gp inj (fun a => hJTranspose (I₀ a)) (e2.self_of_nhds.trans z)).imp fun C h =>
        (h.and e2).mono fun w' a => a.2.ge.trans a.1, fun z => ⟨?_, fun t => ?_⟩⟩
      · refine prodLeNorm addBound_2 gp inj (fun a => hJTranspose (I₀ a)) (z.trans_eq e2.self_of_nhds.symm) (fun a => hJTranspose fun i => K (a, i)) ?_
        filter_upwards [e1, c1.eventually_const_lt z] with w' a b i
        simp only [← a]
        exact hC _ _ b
      · obtain ⟨g, D, a1, a2, a3⟩ := S.iter.last p _ _ _ _ comapIffValuation w m j ρ (fun a i => Pi.single (I₀ a i) 1)
          (fun a v₀ => (e w m _ _).trans (last _ _)) (by simpa only [e w m, ← hx, ← hW] using z) t
        have e3Impl : ∀ᶠ s : ℂ in 𝓝 0, w + s • t ∈ U :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • t) 0).eventually_mem (hs.1.mem_nhds (by simpa using m))
        refine ⟨g, D, a1, a2.trans ?_, (a3.and e3Impl).mono fun s a => a.1.trans_eq ?_⟩
        · simp only [e _ e3Impl.self_of_nhds, ← hx, ← hW]
        · simp only [e _ a.2, ← hx, ← hW])
  choose f g g0Impl hg using key
  have efImpl : ∀ K, ∃ f' : A, (K = Function.uncurry I₀ → f' = ∏ K, g K) ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 →
      0 < W φ ∧ φ f' = φ (∏ K, g K) * (Matrix.of fun a => C φ fun i => K (a, i)).det := fun K => by
    have n : ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 → φ (g K) ≠ 0 := fun φ h =>
      Finset.prod_ne_zero_iff.1 (map_prod φ g _ ▸ h) K (Finset.mem_univ K)
    by_cases h : K = Function.uncurry I₀
    · refine ⟨_, fun _ => rfl, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := (hg K φ (n φ h0)).1
      have e : (Matrix.of fun a => C φ fun i => K (a, i)) = 1 := Matrix.ext fun a => by
        refine (Fintype.linearIndependent_iffₛ.1 ((gp _ _ _).1.1 (hW φ ▸ z))) _ _ ((hC φ _ z).trans ?_)
        simp [h, one_apply]
      rw [e, det_one, mul_one]
    · refine ⟨f K * ∏ K' ∈ Finset.univ.erase K, g K', fun h' => (h h').elim, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := n φ h0
      rw [(hg K φ z).2, ← Finset.mul_prod_erase _ g (Finset.mem_univ K), map_mul, map_mul]
      field_simp
  choose f' h1 h2 using efImpl
  refine ⟨j, ρ, fun φ => W φ / ‖φ (∏ K, g K)‖ ^ 2, f', ∏ K, g K, ⟨ackBound_4, Finset.prod_ne_zero_iff.2 fun K _ => g0Impl K, _, h1 _ rfl⟩,
    last, fun φ h0 => ?_⟩
  have z := (h2 (Function.uncurry I₀) φ h0).1
  have n : ‖φ (∏ K, g K)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨by positivity, fun v => Eq.trans ?_ (condLeCard gp (matrixIdentity_5 ϑ δ G' P φ j) (fun a => x φ (I₀ a)) (C φ)
    (fun I => (hC φ I z).trans (hx φ I)) v).symm⟩
  simp only [singleIdentity_2, (h2 _ φ h0).2, mul_assoc, ← Finset.mul_sum, norm_mul, ← hW]
  field_simp

end ProjectiveVarieties

import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace closedFinBasis

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem aevalIdentity_103 (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (natDegreeNeEval e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ natDegreeNeEval e = l :=
    e.ext fun i => by simp [natDegreeNeEval]
  exact LinearMap.congr_fun h w

theorem bindIdentity_10 (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => natDegreeNeEval e (f k)) (natDegreeNeEval f w) = natDegreeNeEval e w := by
  have h : (bind₁ (fun k => natDegreeNeEval e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ natDegreeNeEval f = natDegreeNeEval e :=
    f.ext fun k => by simp [natDegreeNeEval]
  exact LinearMap.congr_fun h w

theorem bindNeZero_3 (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => natDegreeNeEval f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => natDegreeNeEval e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [bindIdentity_10] at h1
  simpa [natDegreeNeEval, bind₁_X_left] using h1

theorem valuationEqUnder {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (valuationEqUnder V ev T γ hT m b hb) (hT c hc)

end closedFinBasis

theorem closedFinBasis : FramesBaseCondition := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.isAlgClosedInProof_2
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : rootsInProof S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨isAlgClosedIsLocalRing K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (coeffEqSupport Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (coeffEqSupport Ω (ℓ k) : K)) (bind₁ (fun i => natDegreeNeEval f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply closedFinBasis.bindNeZero_3 e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (coeffEqSupport Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => coeffEqSupport Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (coeffEqSupport Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (coeffEqSupport Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have canonicalHeights_8 : (fun k => l (f k)) = fun k => (coeffEqSupport Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have logHeightLeFinrank : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← canonicalHeights_8, aeval_bind₁] at hℓ
    simpa only [closedFinBasis.aevalIdentity_103] using hℓ
  refine valuationBound_29.mpr ⟨_, logHeightLeFinrank, fun V hV => ?_⟩
  have hg : ∀ a ∈ natDegreeNeEval e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [closedFinBasis.aevalIdentity_103, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (coeffEqSupport Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V := by
      have := valuationBound_27 (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    specIffTop (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := valuationLeMul_3 (γ' := logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact closedFinBasis.valuationEqUnder V _ _ _ hg m a ha) h3
  rw [addBound_14, powIdentity_25]
  exact h4

end Arithmetic.Parshin.LatticeChernInequality

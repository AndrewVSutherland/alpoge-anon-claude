import P.FunctionFieldValuations.LaurentExpansions.EvalIdentity

namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V AevalAevalCImageSubsetNonunitsTheory
open scoped Classical

theorem powNonnegInd (h : GenerateGenerateContractData) : DepStdCondition := by
  intro K L _ _ _ _ _ _ W hW m Q d hQ hg hd
  obtain ⟨C, hC⟩ := existsAevalIdentityFin hd
  obtain ⟨_, ν, hν⟩ := powNonneg_2 h hW hQ hg
  obtain ⟨_, ν, hν, ht⟩ := existsMatrixCondition h hW ν hν
  obtain ⟨f, η, H⟩ := existsHDHc h hW hd hC ν hν ht
  obtain ⟨e, ind, sp, red, he⟩ := h.lattice K L W hW f H.algebraicIndependentEqZero (pImpl (2 • (natDegreeBound K f)⁻)) inferInstance
  have H' : ∀ b : Bool, SmoothSmoothBijContDiffOnData W Q d C (if b then f⁻¹ else f) (if b then η * f ^ 2 else η) := by
    rintro (_ | _)
    exacts [H, H.fderivIdentity h hW hd hC]
  choose s hs evalEqFderiv using fun b => (H' b).valuationIdentity_6 h hW hd hC
  let Δ : BaseRedAlgebraMapOnFunData K L m := ⟨_, fun i => η * e i, f, η, s⟩
  have h0 : ∀ y, OfEquivEquivCondition W.toSubring Δ.e y ↔ y ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, y / η ∈ V.V := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ x, y = η * x := ⟨y / η, (mul_div_cancel₀ _ H.ne).symm⟩
    rw [H.ringHomIffBind, mul_div_cancel_left₀ _ H.ne, ← he]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    simp only [Δ, ← mul_smul_comm, ← Finset.mul_sum, mul_right_inj' H.ne]
  have h1 : ∀ b y, OfEquivEquivCondition W.toSubring Δ.e y ↔ y ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))) ∧
      ∀ V ∈ isReducedCompleteOrthogonal W (Δ.φ b), y / Δ.u b ∈ V.V := by
    rintro (_ | _) y
    · exact h0 y
    · rw [h0]
      change _ ↔ _ ∧ ∀ V ∈ isReducedCompleteOrthogonal W f⁻¹, y / (η * f ^ 2) ∈ V.V
      rw [(h.closure K L W hW f H.algebraicIndependentEqZero).2.2.1]
      refine and_congr_right fun _ => forall₂_congr fun V hV => ?_
      simp only [← V.V.valuation_le_one_iff, map_div₀, map_mul, map_pow, valuationEqOne_113 hV, one_pow, mul_one]
  have ring : ∀ b, Δ.ring W.toSubring b = subringInProof_23 W.toSubring (Δ.φ b) := fun b => (H' b).genEqSubring h hW (h1 b)
  have int : ∀ b i, Δ.e i / Δ.u b ∈ subringInProof_23 W.toSubring (Δ.φ b) := fun b i => (ring b).le (genMembership ⟨i, rfl⟩)
  have eeImpl : ∀ i, Δ.e i / Δ.η = e i := fun i => mul_div_cancel_left₀ _ H.ne
  refine ⟨Δ, H.algebraicIndependentEqZero, ind.map' (LinearMap.mulLeft K η) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ H.ne)),
    fun C' hC' => ?_, fun b => ⟨(h1 b _).2 ⟨?_, fun V _ => ?_⟩, (ring b).ge (genLeSubring _ _ (genMembership rfl))⟩, int,
    fun b => subEqSubmoduleSystem h hW (H' b).algebraicIndependentEqZero (ring b), fun b c hc => ?_, fun b => ?_, fun b => ?_, ?_⟩
  · obtain rfl : C' = C := Finsupp.ext fun P => (hC' P).trans (hC P).symm
    change Submodule.span K (Set.range (LinearMap.mulLeft K η ∘ e)) = _
    rw [Set.range_comp, Submodule.span_image, sp]
    ext y
    exact ⟨fun ⟨x, hx, c⟩ => c ▸ (H.ringHomIffBind x).2 hx, fun c => ⟨y / η, (H.ringHomIffBind _).1
      (by rwa [mul_div_cancel₀ _ H.ne]), mul_div_cancel₀ _ H.ne⟩⟩
  · refine (addIff_4 (H' b).ne).2 ?_
    rw [(H' b).div]
    exact nsmul_nonneg (negPart_nonneg _) 2
  · rw [div_self (a := Δ.u b) (H' b).ne]; exact one_mem _
  · obtain ⟨c₁, c₂, c₃, c₄⟩ := hs b c hc
    have c₀ : c.φ = Δ.φ b := c₁
    exact ⟨c₀, c₃, (ring b).ge (c₀ ▸ c₂.1), fun i => c₂.2.1 (c₀ ▸ int b i), c₄⟩
  · rw [ring]; exact evalEqFderiv b
  · obtain ⟨β, p, i, a, a', a'', -⟩ := (h.frame K L W hW (Δ.φ b) (H' b).algebraicIndependentEqZero).2.2
    exact ⟨β, p, i, fun j => (ring b).ge (a j), a', a''⟩
  · simp only [ring, eeImpl]
    exact evalIdentity_3 h hW H.algebraicIndependentEqZero (fun i => eeImpl i ▸ int false i) red

end Arithmetic.FunctionFieldValuations

import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.IntegralClosurePiApplyEqSumUniv
import P.ShafarevichVarieties.ComputableSearch.Lift
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces
namespace ProjectiveVarieties.E
open hPowBound_120 SkolemExistsIntegralMultiplesTheory

theorem hPowBound_120.sMemEval (o : CramerGeneratesSolutionsGlobalData) (fs : InjectiveRangeCondition_5) {N n d a b k e' : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] [Fintype J] (j : A →+* K) (φ : K →+* L) (inj : Function.Injective j)
    {D : A} (D0Impl : D ≠ 0) {G : J → AddSubmonoidSubmoduleCarrier N A} {γ : singleIdentityLeD N n a L} {Z : Set L} (nN : n + 1 ≤ N) (hG : ∀ t, (G t).IsHomogeneous d) (hZImpl : ∀ t ∈ Z, ∃ x, φ.comp j x = φ.comp j D * t)
    (traceEqZero : IsHomogeneousSubalgebraCondition_2 Z n a b k e' (toAffinePoint (φ.comp j) G) γ) (pc : MatrixEvalCondition Z k (toAffinePoint (φ.comp j) G)) (O : ValuationSubring K) (hO : ∀ c, j c ∈ O) : CondSuccCondition n a b O (j D ^ 2) (inrBound (gen (toAffinePoint j G))) := by
  have ii : Function.Injective (φ.comp j) := φ.injective.comp inj
  have d0 : j D ≠ 0 := (map_ne_zero_iff j inj).2 D0Impl
  have bbImpl : toAffinePoint φ (toAffinePoint j G) = toAffinePoint (φ.comp j) G := funext fun t => map_map j φ (G t)
  have mulBoundInProof : ∀ (k : Type) [Field k] (χ : K →+* k) (x : Fin N → k), subringInProof_3 (inrBound (gen (toAffinePoint j G))) χ x ↔ x ≠ 0 ∧ ∀ t, eval₂ (χ.comp j) x (G t) = 0 := fun k _ χ x =>
    ((o.sat N K (gen (toAffinePoint j G))).2.2.2.1 k χ x).1.trans (((o.gen N K J (toAffinePoint j G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun t => (eval₂_map j x χ (G t)).congr_left)))
  obtain ⟨-, γ₀, g0Impl, can⟩ := (fs N n d a b k e' K L J φ Z (toAffinePoint j G) φ.injective (fun t m => by
    obtain ⟨x, h⟩ := hZImpl t m
    refine ⟨j x / j D, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero φ).2 d0), mul_comm]
    exact h) fun t => (hG t).map j).2 γ nN (by rw [bbImpl]; exact traceEqZero)
  choose γ₁ g1 using fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => hPowBound_120.lift (φ.comp j) fun α => hZImpl _ ((traceEqZero.1 u.1 u.2).2.2 α)
  have g2 : ∀ l S, map j (γ₁ (l, S)) = C (j D) * γ₀ l S := fun l S => map_injective φ φ.injective (by
    rw [map_map, g1, map_mul, map_C, g0Impl]
    rfl)
  have cn : IsHomogeneousEvalCondition n a b e' (gen (toAffinePoint j G)) fun l S => map j (γ₁ (l, S)) := by
    refine ⟨fun l S => ?_, fun k _ χ x x0 hx => ?_⟩
    · show (map j (γ₁ (l, S))).IsHomogeneous _
      rw [g2]
      exact (can.1 l S).C_mul _
    obtain ⟨w, c, li, s, c0, hc⟩ := can.2 k χ x x0 hx
    refine ⟨w, χ (j D) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 d0) c0, fun l S => ?_⟩
    show eval₂ χ x (map j (γ₁ (l, S))) = _
    rw [g2, eval₂_mul, eval₂_C, hc]
    ring
  refine ⟨⟨e', _, ((o.sat N K _).2.2.2.2.2.1 n a b e' _).2 cn, fun l S α => (coeff_map j _ α).symm ▸ hO _, fun L' _ χ O' x cm hx inlInProof ⟨i, xiImpl⟩ => ?_⟩, fun l _ ⟨i, li⟩ => ?_⟩
  · subst cm
    by_contra! h
    obtain ⟨m, -, q, hq, e⟩ := (traceEqZero.2 i).2.1
    have tendstoGtAtTop : 0 < O'.valuation (χ (j D ^ 2)) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 (pow_ne_zero 2 d0)))
    have mem := powMemIdeal ii D (H := Sum.elim (toAffinePoint (φ.comp j) G) fun u : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ u.1 u.2) (q := q) (H₁ := Sum.elim (fun t => C D * G t) γ₁) (f := X i ^ m)
      (fun t α => hZImpl _ ((hq t).2 α)) (Sum.forall.2 ⟨fun t => by
        rw [Sum.elim_inl, Sum.elim_inl, map_mul, map_C]
        rfl, g1⟩) (by
        rw [map_pow, map_X]
        exact e)
    have := small (f := χ.comp j) (O := O') hO inlInProof (G := Sum.elim (fun t => C D * G t) γ₁) tendstoGtAtTop (Sum.forall.2 ⟨fun t => by
      rw [Sum.elim_inl, eval₂_mul, ((mulBoundInProof L' χ x).1 hx).2 t, mul_zero, map_zero]
      exact tendstoGtAtTop, fun u => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact h u.1 u.2⟩) mem
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow O'.valuation (x i), xiImpl, one_pow, mul_one, RingHom.comp_apply, map_pow j] at this
    exact lt_irrefl _ this
  · obtain ⟨P, P', pp, hP⟩ := pc
    obtain ⟨O', rfl⟩ := up φ O
    have finsuppAntidiagIffDegree : ∀ t, ProjectiveVarietiesCondition Z k t → φ (j D) * t ∈ O' := fun t ⟨c, hc, e⟩ => optionEquivLeftEqZero O' (hO D) (fun m => by
      obtain ⟨x, h⟩ := hZImpl _ (hc m)
      rw [← show φ (j x) = φ (j D) * c m from h]
      exact hO x) e
    have analyticAtInProof : l i ≠ 0 := fun z => by
      rw [z, map_zero] at li
      exact zero_ne_one li
    have u : O'.valuation (φ (l i)) = 1 := le_antisymm ((O'.valuation_le_one_iff _).2 (((O'.comap φ).valuation_le_one_iff _).1 li.le)) (by
      have : φ (l i)⁻¹ ∈ O' := ((O'.comap φ).valuation_le_one_iff _).1 (by rw [map_inv₀, li, inv_one])
      rwa [← O'.valuation_le_one_iff, map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero φ).2 analyticAtInProof)))] at this)
    obtain ⟨m, x0, le⟩ := row O' ((map_ne_zero φ).2 d0) pp (fun s t => finsuppAntidiagIffDegree _ ((hP s).2 t).2) (l := fun s => φ (l s)) u
    refine ⟨L, inferInstance, φ, O', _, rfl, (mulBoundInProof L φ _).2 ⟨x0, fun t => ?_⟩, fun s => finsuppAntidiagIffDegree _ ((hP m).2 s).1, (congrArg O'.valuation (map_pow φ (j D) 2)).trans_le le⟩
    let _ := (φ.comp j).toAlgebra
    have z : aeval (P m) (G t) = 0 := (eval_map (φ.comp j) (P m) (G t)).symm.trans ((hP m).1 t)
    exact (evalIff (hG t) (φ (j D)) (P m)).trans (by rw [z, mul_zero])

theorem computableConstMap_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5 → CoeffFinrankCondition_2 → CoeffFinrankCondition_3 := by
  intro o e fs ⟨c, cc, hc⟩
  refine ⟨fun σ => c σ + 2, ((e.searchInProof c fun _ => 2).2 cc (Computable.const 2)).1, fun σ s N n d a b K _ _ F l a0 aMemIntermediateField H h1 hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, D0Impl, IsIntegralIsIntegralAlgebraMap, nN, hG, eg, -, hZImpl, traceEqZero, pc⟩ := hc σ s N n d a b K F l a0 aMemIntermediateField φ H h1 hF
  refine ⟨D ^ 2, pow_pos D0Impl 2, ?_, fun O => ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg D) IsIntegralIsIntegralAlgebraMap 2).trans (e.searchInProof_2 (c σ) 0 _ 0 2 H H Module.finrank_pos h1).2.2.2.2.1
  have q := hPowBound_120.sMemEval o fs (algebraMap (𝓞 K) K) φ RingOfIntegers.coe_injective (D := D) (Nat.cast_ne_zero.2 D0Impl.ne') nN hG
    (fun t m => (hZImpl t m).imp fun x h => h.trans (by rw [map_natCast])) traceEqZero pc O fun x => int O x.isIntegral_coe
  rwa [eg, map_natCast, ← Nat.cast_pow] at q
end ProjectiveVarieties.E

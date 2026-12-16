import P.PadicFrobeniusMethod.WeightSupportedMatrices.FractionRingFormallyUnramified
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
open Matrix Filter MvPowerSeries PadicFrobenius PadicFrobenius.FrobeniusMatrices

theorem sumIdentity_300 {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ} {A : Type} [CommRing A] (G : TwoFamGenSymData H μ A) {h W : MatrixMvPolynomialCondition n A} (e : h = G.h) {Y : FlipCondition n A}
    (lo : SubmoduleCondition H μ ⊤ W) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : FlipCondition n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.submoduleInProof_174 b y]; simp)) _
  rw [← mulVec_mulVec, G.addIdentity_65 lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem mvPowerSeriesDegree : MvPowerSeriesDegreeCondition := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × MatrixMvPolynomialCondition s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ BaseIntNotPairCases (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → TrdegGeneralTypeCondition z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : transLeExpLeExpLe (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := valuationIdentity_2 hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact monomialMembershipSumMemMem (subringGtC hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := subringMembership_65 hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (bMemSubring hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y hMap_4 hMap_6 hMap_26 using fun i : ι => i.2.2.2.1.expIdentity_11
  have ContainsSpecialLinearPtsCondition : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : FlipCondition _ ℂ) a b := fun a b => funext fun i => congrFun₂ (hMap_4 i) a b
  have hY : ∀ k ≤ J + 1, aInProof_2 (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => aMemAdd (fun _ => subringMembership_31 hX) (ContainsSpecialLinearPtsCondition a b ▸ oneApplyExactsGt a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (hMap_26 i (pderiv j)) a b]
      refine aInProof_2.mul (transLeExpLeExpLe.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact sumMemT_2 fun l => mul_mem (pderivMembership j (aMembership_19 e (a2 _))) (aMembership_19 (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (isUnitAbsLe s).map τ
  suffices h : ∀ k ≤ J + 1, transLeExpLeExpLe (subringMvPowerSeries_5 (Fin d) (subringInProof_4 hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (sumMemT_2 fun b => mul_mem (hY _ e a b) (monomialMembershipSumMemMem (subringGtC hX (isAlgebraicAlgebraMap_4 ((isUnitAbsLe s).h b)))))
      (sumMemT_2 fun b => mulMemAdd_12 (sub_mem (hY _ e a b) (oneApplyExactsGt a b)) (by
        rw [map_sub, ContainsSpecialLinearPtsCondition, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => sumIdentity_300 G ((isUnitAbsLe s).injDiagonalMapEq τ G) i.2.2.2.1.low.1 (hMap_6 i) w]
    exact this

end PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition

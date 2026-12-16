module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.CardEqValue
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HomogeneousIdentity
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HomogeneousGtAeval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ArithmeticCondition_23
variable (S : UltrafilterTendstoTendstoCharZero) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem evalIdentity_111 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aevalEqAlgebraMap_2 hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.Point K₀ × S.G.Point S.E)}

private theorem constMemJ
    (hJImpl : ∀ (Q : S.G.Point K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.Point S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := LogForms.Point.SrcCompatAevalIffTgtData.interiorInProof (LogForms.Point.repInProof c)
  have hc : (S.const K₀ c).SrcCompatAevalIffTgtData fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (LogForms.Point.repInProof c)
  obtain ⟨q, hq, hJq⟩ := hJImpl _ _ hc b hb (by simpa using hcb)
  have hq' : q.SrcCompatAevalIffTgtData c.1.rep := by simpa using hq
  rwa [LogForms.Point.SrcCompatAevalIffTgtData.ext hq' (LogForms.Point.repInProof c)] at hJq

private theorem jMembership
    (hJImpl : ∀ (Q : S.G.Point K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.Point K₀} {p : S.G.Point S.E} (hZImpl : Z.SrcCompatAevalIffTgtData ζ) (hp : p.SrcCompatAevalIffTgtData x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, hJq⟩ := hJImpl Z (fun l => X l) (by simpa using hZImpl) o hΛ (by simp [hxo])
  have hq' : q.SrcCompatAevalIffTgtData x := by simpa using hq
  rwa [LogForms.Point.SrcCompatAevalIffTgtData.ext hq' hp] at hJq

end ArithmeticCondition_23

open ArithmeticCondition_23 in
theorem arithmeticCondition_127 : ArithmeticCondition_23 := by
  intro _ _ SL aevalIdentityEqArithmeticAction AC S K _ _ _ _ P _ S₀ G₀ hCardIdentity_4 hG₀ o e he h0
  classical
  obtain ⟨OnePointCenterInvariantCondition, _, _, _, _, Y, hY, hRangeIffAeval⟩ := hCardIdentity_4.2.2.2
  have hHIdentityIdentity_2 : S.addSubgroupPoint Y = S₀ := hIdentity_9 S hRangeIffAeval
  have ecInProof_3 : S.StepSubmoduleSystemCondition Y Y := AC S OnePointCenterInvariantCondition OnePointCenterInvariantCondition Y Y hY (by
    rw [hHIdentityIdentity_2, ← hRangeIffAeval]
    exact (S.supportMatrixIffSpecialises Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, hZImpl, hMkSubMk_7⟩ := hG₀.2.2.2
  have hHIdentityIdentity : S.addSubgroupPoint Z = G₀ := hIdentity_9 S hMkSubMk_7
  obtain ⟨m, hm, realInProof_59⟩ := UltrafilterTendstoTendstoCharZero.AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup S hG₀
  have hMkSubMk : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := hCardIdentity_4.2.2.1 m hm s hs
    exact realInProof_59 s' (AddSubgroup.mem_top s')
  have hLe_130 : S₀ ≤ S.addSubgroupPoint Z := hHIdentityIdentity ▸ hMkSubMk
  have hloc : ∀ p, p ∈ G₀ → Z.Specialises S.E p := fun p hp => by
    have : p ∈ S.supportMatrix Z := by rw [hMkSubMk_7]; exact hp
    exact this
  have hZ0 : Z.Specialises S.E (0 : S.G.Point S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := LogForms.Point.Specialises.lamNeZero hZ0 (LogForms.Point.repInProof Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with aevalInProof_102
  have hζ : Z.SrcCompatAevalIffTgtData ζ := by
    have := (LogForms.Point.repInProof Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [aevalInProof_102, div_eq_inv_mul]
  have hIdealIdentity_8 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.intermediateFieldEqTop S hZImpl hζ hIdealIdentity_8
  obtain ⟨n, Ψ, hn, hTorsionPoints_2, hMulEqMemInsert, hMkSubMk_9, hMkSubMk_5, hMkSubMk_8, hyDImpl⟩ := cardEqValue S SL Y hY ecInProof_3 Z hZImpl
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => homogeneousIdentity_2 S Y hY ecInProof_3 S₀ hRangeIffAeval hCardIdentity_4.2.2.1 Z hZImpl hLe_130 Ψ hMkSubMk_5 hMkSubMk_8 hyDImpl hs f hf
  obtain ⟨d, a, ha, hAnalyticAtEqBy_3⟩ := mvPolynomialGtAeval S hgen hIdealIdentity_8 Ψ
  obtain ⟨l₀, hPointInterior, hl₀⟩ := LogForms.Point.SrcCompatAevalIffTgtData.interiorInProof hAnalyticAtEqBy_3
  obtain ⟨g₀, hg₀, x₀, hx₀, -, hEvalIdentity_81⟩ := evalIdentity_235 S hζ hIdealIdentity_8 (ha l₀) hl₀
  have hMkSubMk_2 : g₀ ∈ G₀ := by rw [hMkSubMk_7] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hZImpl
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [hHIdentityIdentity]; exact hMkSubMk_2⟩)
  have hLocEqZ : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, hAddEqMul_5, hMkSubMk_11, hArithmeticCondition⟩ := existsAddSubgroupPoint S hζ hIdealIdentity_8 h0 he1 hZ0
  obtain ⟨w, complexInProof_13, hw0⟩ := mvPolynomialGtEval_2 S hζ hIdealIdentity_8 h0 he1 hZ0 g₀
  have hSubmoduleEqBy_24 := homogeneousGtAeval S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [hLocEqZ]; exact complexInProof_13) ha hAnalyticAtEqBy_3
  rw [zero_add] at hw0
  obtain ⟨u, hu, tendstoAtTop_26⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hx₀ hw0
  have hne0 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [evalIdentity_111 S tendstoAtTop_26 (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) hEvalIdentity_81
  obtain ⟨hSAInProof, -, hHomogeneous_18⟩ := hAddEqMul_5 _ _ hSubmoduleEqBy_24 l₀ hPointInterior hne0
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ hSAInProof with depInProof_147
  have mvPowerSeriesConstantCoeff_4 : (Φ, (0 : S.G.Point S.E)) ∈ J₀ := by
    have := J₀.sub_mem hHomogeneous_18 (constMemJ hAddEqMul_5 hSAInProof)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have hPointEqJMembership : (Z, (0 : S.G.Point S.E)) ∈ J₀ := jMembership hAddEqMul_5 hζ h0 he.1 he1
  obtain ⟨f', hMkSubMk_6, hMkSubMk_10⟩ := hMkSubMk_11 _ _ mvPowerSeriesConstantCoeff_4
  obtain ⟨c, hc, hce⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h0 hMkSubMk_10
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF aevalIdentity_916 using fun l => aevalIdentity_35 (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with hfdefImpl
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have hAevalEqAlgebraMap_11 : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [hfdefImpl, map_mul, aeval_C, aevalIdentity_916 l K₀ ζ hIdealIdentity_8]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := aevalIdentity_916 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [hfdefImpl, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have hCoeffIdentity_2 : Φ.SrcCompatAevalIffTgtData fun l => aeval ζ (f l) := by
    have := hMkSubMk_6.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [hAevalEqAlgebraMap_11 l]
  have hSubEqHomogeneous : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ hSAInProof := by
    rw [depInProof_147, map_sub, map_nsmul, hLocEqZ, map_nsmul (S.const K₀), smul_add]
    abel
  have hAbsNormIdentity : S.StepSubmoduleSystemCondition Y (Φ - n • Z) := by
    rw [hSubEqHomogeneous, iffLam S]
    intro D
    have h1 := (iffLam S).1 (filterEqMvPolynomial S hTorsionPoints_2 σ) D
    exact (h1.add (LamAlgebraMapCondition.const _)).intermediateFieldGt (LamAlgebraMapCondition.const _)
  have hValueNonneg : (Φ - n • Z).Specialises S.E (0 : S.G.Point S.E) := by
    have := J₀.sub_mem mvPowerSeriesConstantCoeff_4 (J₀.nsmul_mem hPointEqJMembership n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact hArithmeticCondition _ _ this
  have hPointSpecialises : ∀ q : S.G.Point S.E, (Φ - n • Z).Specialises S.E q → q ∈ S₀ := fun q hq => by
    have h := aevalIdentityEqArithmeticAction S OnePointCenterInvariantCondition K₀ Y (Φ - n • Z) hY hAbsNormIdentity q hq 0 hValueNonneg
    rw [sub_zero, hHIdentityIdentity_2] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, hLe_130 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set matrixInProof_967 : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, hLe_130 hs⟩)
    have tendstoAtTop_25 : S.G.map S.homogeneous ((matrixInProof_967 : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have hHomogeneousEqConst_2 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := homogeneousEqP_3 S σ Z
      rw [hLocEqZ, map_add, wittVectorIdentity_12] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (matrixInProof_967.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [homogeneousIdentity, hLocEqZ, map_add, tendstoAtTop_25, hHomogeneousEqConst_2, map_sub, wittVectorIdentity_12]
      abel
    have h := hInv s hs _ hconj
    simp only [homogeneousIdentity] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [homogeneousEqP_2] at h'
    rw [depInProof_147, map_sub, h', wittVectorIdentity_12]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo mkSubMk => ?_⟩
  have realInProof_45 := hloc p hp
  obtain ⟨J, hJ1, -, idealCondition⟩ := existsAddSubgroupPoint S hζ hIdealIdentity_8 hx hxo realInProof_45
  obtain ⟨p', hp', hHpInProof_2⟩ := hJ1 Φ f hCoeffIdentity_2 o he.1 mkSubMk
  refine ⟨p', hp', ?_, fun s hs y hy hyo hpInProof_3 => ?_⟩
  · have dependsOnInProof_16 := jMembership hJ1 hζ hx he.1 hxo
    have := J.sub_mem hHpInProof_2 (J.nsmul_mem dependsOnInProof_16 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact hPointSpecialises _ (idealCondition _ _ this)
  · obtain ⟨w', hMkSubMk_4, hMkSubMk_3⟩ := mvPolynomialGtEval_2 S hζ hIdealIdentity_8 hx hxo realInProof_45 s
    have tendstoAtTop_25 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, hLe_130 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have hContinuousWithinAtGt := homogeneousGtAeval S hζ _ (by rw [tendstoAtTop_25]; exact hMkSubMk_4) hfh hCoeffIdentity_2
    rw [hΦinv s hs] at hContinuousWithinAtGt
    obtain ⟨v, hvImpl, hvy⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hy hMkSubMk_3
    have logHeightLeFinrank : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => evalIdentity_111 S hvy (hfh l)
    obtain ⟨q, hq, hJq⟩ := hJ1 Φ _ hContinuousWithinAtGt o he.1 (by rw [logHeightLeFinrank]; exact mul_ne_zero (pow_ne_zero _ hvImpl) hpInProof_3)
    have h0q := J.sub_mem hJq hHpInProof_2
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (valueEqZero_211 S (idealCondition _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N hvImpl))
    have hfunImpl : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [logHeightLeFinrank, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hvImpl)]
    rw [← hqp, hfunImpl]
    exact hq'

end Corollaries.LogCotangent

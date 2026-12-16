import P.IntegralShimuraModels.IntegralExpansions.ProdIdentity
import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open MvPowerSeries PureShimura.GradedRingModels IsLocalRing
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def subringMvPowerSeries_4 (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def mvPowerSeriesResidueField : subringMvPowerSeries_4 V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem subringIffSubtype : subringInProof_21 V F ↔ F ∈ subringMvPowerSeries_4 V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem subtypeEqResidue (F : MvPowerSeries σ V) : mvPowerSeriesResidueField V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem sMODIffPow (F : subringMvPowerSeries_4 V σ) : subringInProof_5 V F.1 ↔ mvPowerSeriesResidueField V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [subtypeEqResidue, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (valuationEqOne_14 (coeff a F)).symm
theorem subringInProof_79 (h : subringInProof_21 V F) (h' : subringInProof_21 V G) : subringInProof_21 V (F * G) := subringIffSubtype.2 (mul_mem (subringIffSubtype.1 h) (subringIffSubtype.1 h'))
theorem subringInProof_93 (h : subringInProof_21 V F) (h' : subringInProof_21 V G) : subringInProof_21 V (F - G) := fun a => sub_mem (h a) (h' a)
theorem subringMvPowerSeries_7 {c : ℂ} (h : c ∈ V) : subringInProof_21 V (C c : MvPowerSeries σ ℂ) := subringIffSubtype.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem subringInProof_111 (h : subringInProof_5 V F) : subringInProof_21 V F := fun a => constantCoeffIff (h a)
theorem addIdentity_37 (h : subringInProof_5 V F) (h' : subringInProof_5 V G) : subringInProof_5 V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem subringInProof_67 (h : subringInProof_5 V F) (h' : subringInProof_5 V G) : subringInProof_5 V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem subringIff_15 (h : subringInProof_21 V F) (h' : subringInProof_21 V G) : subringInProof_5 V (F * G) ↔ subringInProof_5 V F ∨ subringInProof_5 V G := by
  have := sMODIffPow ((⟨F, subringIffSubtype.1 h⟩ : subringMvPowerSeries_4 V σ) * ⟨G, subringIffSubtype.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← sMODIffPow, ← sMODIffPow] at this
theorem mulMemNonunits (h : subringInProof_5 V F) (h' : subringInProof_21 V G) : subringInProof_5 V (F * G) := (subringIff_15 (subringInProof_111 h) h').2 (.inl h)
theorem subringInProof_204 {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, subringInProof_21 V (a i)) :
    (subringInProof_21 V F → subringInProof_21 V (subst a F)) ∧ (subringInProof_5 V F → subringInProof_5 V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, subringInProof_21 V (d.prod fun s e => a s ^ e) := fun d => subringIffSubtype.2 (prod_mem fun i _ => pow_mem (subringIffSubtype.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : toLexInProof m} {x : T.X}
theorem pderivIdentity_8 {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem valuationEqOne_15 {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (valuationLtOne_10 (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem chartImpl (G : TwoFamGenSymData m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.aevalMemDegree V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, arithmeticMemR G c I⟩) = 1) ∧
    ∀ i, m.DifferentiableExpCondition_2 V → O.valuation (ψ (onePointSubfield m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.aevalMemDegree V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := valuationEqOne_15 (s := .univ) (a := fun I => ψ ⟨_, m.topBound_5 (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.lamMembership V (I 0)) (topMembership G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.aevalMemDegree V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.aevalMemDegree V c⟩ ⟨_, mul_mem (m.lamMembership V (I 0)) (topMembership G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact valuationEqOne_15 (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [onePointSubfield] using q.symm)))).trans
        (show O.valuation (ψ (onePointSubfield m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem hNeInProof (h : V.valuation (T.ev x (prodMemF m c I)) = 1) : T.ev x (prodMemF m c I) ≠ 0 ∧ prodMemF m c I ≠ 0 :=
  ⟨(valuationIffCoeff.1 h).1, fun e => (valuationIffCoeff.1 h).1 (by rw [e, map_zero])⟩

theorem coeffIdentity_91 (G : TwoFamGenSymData m V p) (hc : c ∈ m.χ) (h : T.ev x (prodMemF m c I) ≠ 0) {Θ τ} (t : intermediateFieldInProof m V c I Θ) (k : inrInl m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [zModIdentity_9 G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : SubfieldSubringCondition) : ValuationSubringAevalCondition := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (chartImpl G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.vMembership h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := polynomialMvPolynomial T m V p G c hc I (hNeInProof u).2
    exact ⟨I, (t.ev x (hNeInProof u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := polynomialMvPolynomial T m V p G c hc I (hNeInProof u).2
  have integrableGt : ∀ a : m.A V ⊤, subringInProof_21 V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (coeffIdentity_91 G hc (hNeInProof u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ le1Impl (m.vMembership h.1 g (b a.2)))
  let ρ := (mvPowerSeriesResidueField V).comp (((τ : T.R →+* matrixInProof_9 T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => subringIffSubtype.1 (integrableGt a))
  have e : ∀ a, subringInProof_5 V (τ a.1) ↔ ρ a = 0 := fun a => sMODIffPow ⟨_, subringIffSubtype.1 (integrableGt a)⟩
  have sp : m.aevalIdentity_2 V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, algebraMapIdentity_45, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (matrixInProof_9 T (ResidueField V)) (FractionRing (matrixInProof_9 T (ResidueField V)))
  refine fun a => ⟨integrableGt a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (matrixInProof_9 T (ResidueField V)))).comp ρ)
    (onePointSubfield m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := isLocalRingIffValuation hp g.existsMvPolynomialTotalDegree.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (onePointSubfield m V (I b))
  have y : ∀ b, ρ (onePointSubfield m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (mvPowerSeriesResidueField V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((subtypeEqResidue (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, pderivIdentity_8]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (pEqZero_7 (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (onePointSubfield m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem mvPolynomialEqEval {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : mvPowerSeries r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem differentialEqAevalAeval (G : TwoFamGenSymData m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ} (b : PbImpl s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : OverValuationCondition m' V (s • g • x) I' τ') (h : ∀ j, subringInProof_21 V (τ (Φ (m'.z j)))) (f : T.R) :
    (subringInProof_21 V (τ' f) → subringInProof_21 V (τ (Φ f))) ∧ (subringInProof_5 V (τ' f) → subringInProof_5 V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from intermediateFieldGt T m' V p G c hc _ I' τ' (hNeInProof u).1 t' _ (τ.comp Φ) e f]
  exact subringInProof_204 (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => subringInProof_93 (h _) (subringMvPowerSeries_7 (k.1 _))

theorem aevalIdentity_5 (ijImpl : ValuationSubringAevalCondition) : IntermediateFieldGeneralType := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' realInProof_77 _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := differentialEqAevalAeval G' b k.2.2.1 k' fun j => (c (onePointSubfield m' V j)).1
  have i := (ijImpl T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := mvPolynomialEqEval R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := mvPolynomialEqEval R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := mvPolynomialEqEval R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((subringIff_15 (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact subringInProof_93 (subringInProof_79 u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert addIdentity_37 (subringInProof_67 (addIdentity_37 (mulMemNonunits ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (mulMemNonunits ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (mulMemNonunits ((c b₁).2 _ _ e₃) (subringInProof_79 u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end PureShimura.IntegralExpansions.P

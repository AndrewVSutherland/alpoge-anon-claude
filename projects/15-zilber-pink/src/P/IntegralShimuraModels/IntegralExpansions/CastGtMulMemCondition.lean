import P.IntegralShimuraModels.IntegralExpansions.QuotientGroupMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem evalEqCons (x : T.X) : ∃ ε, RangeIsAlgClosedCondition x ε ∧ ∀ j f, T.matrixInProof_16 j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.gam f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [gamEqF, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [gamEqMonomial h, Polynomial.derivative_monomial]⟩
theorem valuationLtOne_15 (G : TwoFamGenSymData m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (isHomogeneousIdentity : FamImpl p r x s δ Φ φ) (c : OverValuationCondition m V x I τ) {j : ℕ}
    (d : T.matrixInProof_16 j f) (i : subringInProof_21 V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, RangeIsAlgClosedCondition x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, t3Impl⟩ := isHomogeneousIdentity.tg
  obtain ⟨ε, e1, e2⟩ := evalEqCons x
  obtain ⟨_, _, _, -, valuationLtOne⟩ := G.2
  have tendstoGtAtTop : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have ez : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.z1Impl i), Nat.cast_one, mul_one]
  have hConeEquivFrame : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(isHomogeneousIdentity.pf j).pb, (isHomogeneousIdentity.pf j).pb, T.mvPolynomialNeAeval, smul_smul, mul_comm (s j), mul_smul]
      exact m.z1Impl i t _, (isHomogeneousIdentity.pf j).pb, (isHomogeneousIdentity.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have finrankEqSubmodule : ∀ a, RangeIsAlgClosedCondition x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (valuationEqOne_29 (isHomogeneousIdentity.pf j) c ((isHomogeneousIdentity.fix.2 j).1.symm ▸ isHomogeneousIdentity.fix.1) (onePointSubfield m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : RangeIsAlgClosedCondition x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : subringInProof_21 V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (valuationStrictBound_6 G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (aevalEqPolynomial G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (ez _).symm ▸ c.1.1 _
  have y0Impl : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [prodMemF, mul_left_comm, map_mul (T.ev x), ← ez]
    exact valuationLtOne_16 o (m.vMembership c.1.1 _ (mul_mem (m.aevalMemDegree V a) (topMembership G I))))
  refine (natDegreeNeEval V V.toSubring (residue V) (fun a => (tendstoGtAtTop a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (t3Impl j i).2.trans (if_neg o.symm))
    (fun j => ((t3Impl j j).2.trans (if_pos rfl)).trans_lt valuationLtOne.existsMvPolynomialTotalDegree.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => y0Impl ((tendstoGtAtTop _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (valuationEqOne_29 (isHomogeneousIdentity.pf j) c ((isHomogeneousIdentity.fix.2 j).1.symm ▸ isHomogeneousIdentity.fix.1) (onePointSubfield m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((hConeEquivFrame j _).trans (ez _).symm))))) (fun o => n fun b => (tendstoGtAtTop _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((tendstoGtAtTop _).2 ((congrArg _ (e2 j f d)).trans_lt (valuationLtOne_16 z (natCast_mem V j)))))).imp fun j h u a q b1Impl b2Impl b =>
      (tendstoGtAtTop ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((tendstoGtAtTop _).2 b1Impl)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (valuationEqOne_29 (isHomogeneousIdentity.pf j) c ((isHomogeneousIdentity.fix.2 j).1.symm ▸ isHomogeneousIdentity.fix.1) (onePointSubfield m V (I b))).1).trans ((tendstoGtAtTop _).2 (b2Impl b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [aevalEqPolynomial G c (finrankEqSubmodule _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have k1Impl := congrFun (t2 (a 0) (fun i => a i.succ) fun i => ez i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (k1Impl i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => y0Impl (by rw [o, map_zero]; exact zero_lt_one)) k1Impl))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (aevalEqPolynomial G c (finrankEqSubmodule a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((hConeEquivFrame j _).trans ((mul_one _).trans (ez _)).symm) (fun i => ((t3Impl j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def CastGtMulMemCondition : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, OverValuationCondition m V y I τ → subringInProof_21 V (τ f)) ∧ AevalNormCondition V Δ x f
theorem CastGtMulMemCondition.valuationStrictBound (ijImpl : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (mvPolynomialIff : intermediateFieldAlgebraicClosure m V Δ) (h : CastGtMulMemCondition m V Δ x f) (a : η ∈ Δ) : CastGtMulMemCondition m V Δ x (T.ρ η f) :=
  ⟨((mvPolynomialIff η a).1.1 f).2 h.1, fun y I τ c => ((ijImpl T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((mvPolynomialIff _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (differentialEqAevalAeval G (fun x f => by rw [one_smul, smulInvSmulMulIdentityEq]) c.2.2.1 c' ((mvPolynomialIff η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem totalDegreeEqTrace (ijImpl : ValuationSubringAevalCondition) (etaleLam : SubringIsDomainCondition) (eg : RationalPointAlgebraicNumbers_3) (G : TwoFamGenSymData m V p) (mvPolynomialIff : intermediateFieldAlgebraicClosure m V Δ) (le : m.Γ ≤ Δ) (pt : m.Pt V x) (rtImpl : m.RationalPointInProof AlgebraicNumbersImpl x)
    (h : CastGtMulMemCondition m V Δ x f) (a : η ∈ Δ) (c : OverValuationCondition m V (η • x) I τ) {v} (d : RangeIsAlgClosedCondition (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, AevalNormCondition V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.valuationStrictBound ijImpl G mvPolynomialIff (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (rationalPointSmul rtImpl η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.subringInProof A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := valuationLtOne_51 G l e c.1 (rationalPointSmul rtImpl η)
  obtain ⟨_, _, _, -, valuationLtOne⟩ := G.2
  have := m.haveISubgroupOf l.1
  have := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  have specInProof_3 : u * f ∈ m.B V A := mul_mem u1 (m.valuationBound_12.2 ⟨fx f (Finset.mem_singleton_self f), (m.valuationBound_12.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => valuationLtOne_16
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((valuationStrictBound_6 G c d ((etaleLam T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.adjoinLeSubmodule V b u1))).1 q)
  have := z _ (valuationLtOne.fderivIdentity (pullIdentity (m := m) (m.valuationBound_12.1 specInProof_3).1).1 (m.valuationBound_12.1 (sum_mem fun g _ => l'.adjoinLeSubmodule V g.out.2 specInProof_3)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact valuationLtOne_16 ((k _ g.out.2).2.2 γ b t o) (AlgebraicNumbersMatrixIntermediate.vMembership_2 (depIdentityEq o (((mvPolynomialIff γ b).1.2 x).2 pt)).1 (l'.adjoinLeSubmodule V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), matrixAckMembership (m.valuationBound_12.1 specInProof_3).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.SubringAlgebraMapCondition A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (valuationLtOne_16 (wittVector _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((valuationStrictBound_6 G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [primrecGtUnpair] using this
theorem existsMvPolynomialTotalDegree (ijImpl : ValuationSubringAevalCondition) (etaleLam : SubringIsDomainCondition) (eg : RationalPointAlgebraicNumbers_3) (G : TwoFamGenSymData m V p) (mvPolynomialIff : intermediateFieldAlgebraicClosure m V Δ) (le : m.Γ ≤ Δ) (rtImpl : m.RationalPointInProof AlgebraicNumbersImpl x) (h : CastGtMulMemCondition m V Δ x f)
    (c : OverValuationCondition m V x I τ) {s δ Φ} (pb : PbImpl s δ Φ) (fx : s • δ • x = x) (j : ∀ v, RangeIsAlgClosedCondition x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : OverValuationCondition m V (η • x) I' τ') {v} (d : RangeIsAlgClosedCondition (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, AevalNormCondition V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.algebraicNumbersIdentity η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (ijImpl T m V p G _).1 (((mvPolynomialIff _ a').1.2 x).2 c.1)
  rw [← fIdentity_3 η (m.z i)]
  refine (valuationStrictBound_6 G c d' ((mvPolynomialIff _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (valuationStrictBound_6 G c' d ((mvPolynomialIff η a).2 _ _ _ c' _)).1 q)
    (totalDegreeEqTrace ijImpl etaleLam eg G mvPolynomialIff le c.1 rtImpl (h.valuationStrictBound ijImpl G mvPolynomialIff a) a c' d q z) fun b => ?_)
  have := (valuationStrictBound_6 G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [conjEqOverSpec fx])) ((mvPolynomialIff _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [mulIdentity_114 pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end PureShimura.NumberFieldValuationCondition_2

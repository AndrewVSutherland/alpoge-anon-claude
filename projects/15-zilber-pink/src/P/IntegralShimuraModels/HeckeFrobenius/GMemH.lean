import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation
import P.IntegralShimuraModels.IntegralExpansions.ZMemIsAlgClosed
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.P
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem mvPolynomialInProof_3 (h : subringInProof m A) : m.subringInProof A := ⟨h.1, h.2.1, h.2.2⟩
theorem polynomialMvPolynomial_3 (h : m.subringInProof A) : subringInProof m A := ⟨h.op, h.le, h.idealEqLog⟩
theorem wMemSubmodule {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.aevalEqU B) : f ∈ T.aevalEqU A := fun g k => a g (h k)
theorem cardLePow_5 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.valuationBound_12.2 ((m.valuationBound_12.1 a).imp_left (wMemSubmodule h))
theorem existsLetIMulMembership (l : m.subringInProof A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.aevalEqU B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.adjoinLeSubmodule V (le a) b.2⟩ := by
  letI := l.mulMembership; letI := l.arithmeticActionImpl V; haveI := m.haveISubgroupOf l.op; haveI := l.idealEqLog
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := distLeAdd.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem subringSubtype : SubalgebraSubmoduleSubmodule := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.subringInProof_39 o
  obtain ⟨g, r, e⟩ := existsLetIMulMembership (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, fMemTop_3 (wMemSubmodule i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.polynomialEqEval (subgroupRingAut (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.fMembership_2 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.evalIffSupport a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, wMemSubmodule inf_le_left r⟩⟩⟩
theorem valueNeZero_89 (h : OverValuationCondition m V x I τ) : ∃ c ∈ m.χ, T.ev x (prodMemF m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem compHomSubtypeMem (G : TwoFamGenSymData m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (prodMemF m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.aevalEqU A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.aevalEqU A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (wMemSubmodule le (m.fMembership_3 f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | valueNeZero_2 := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (succPos T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have b1Impl := coeffMemW ⊥ (τ f) (τ g - τ' g) valueNeZero_2 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have b2Impl := coeffMemW ⊥ (τ' g) (τ f - τ' f) valueNeZero_2 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at b1Impl b2Impl
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← b1Impl, ← b2Impl, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, arithmeticMemR G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (subringSubtype T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.lamMembership V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.valuationBoundTransEq (x := x) o le (inv_mem r) fun f s => by
    rw [← smulInvSmulMulIdentityEq, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem algebraicNumbersAlgebraMap : GenNeBotCondition := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := valueNeZero_89 h; compHomSubtypeMem G k n o le τ τ' h.2.2.1 a e
theorem algebraMapIdentity_126 {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : AlgebraicNumbersImpl) x, T.ev x (Ψ (algebraMap AlgebraicNumbersImpl _ a)) = σ a) (a : AlgebraicNumbersImpl) :
    ∃ b : AlgebraicNumbersImpl, b.1 = σ a ∧ Ψ (algebraMap AlgebraicNumbersImpl _ a) = algebraMap AlgebraicNumbersImpl _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    fIdentity_2 fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem algebraMapIdentity_68 {σ : Type} (a : AlgebraicNumbersImpl) : algebraMap AlgebraicNumbersImpl (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem mapDomainEqDegree (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : AlgebraicNumbersImpl) x, T.ev x (Ψ (algebraMap AlgebraicNumbersImpl _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.SubgroupEquivSubmoduleCondition σ Ψ A x x) :
    ∀ f ∈ T.aevalEqU A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := algebraicNumbersAlgebraMap T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := algebraMapIdentity_126 h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap AlgebraicNumbersImpl _ a))) = _
      rw [e', AlgHom.commutes, algebraMapIdentity_68, algebraMapIdentity_68, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (wMemSubmodule le (m.fMembership_2 (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeffMemAlgebraicNumbers (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (f : T.R) (a) : coeff a (τ f) ∈ AlgebraicNumbersImpl := by
  obtain ⟨A, l, h⟩ := m.intCard fun _ : Unit => f
  refine SiegelModularVarieties.InrInlCondition.isLocalRingIdentity (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) (K := AlgebraicNumbersImpl.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (mapDomainEqDegree G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (isAlgebraicInProof_3 r f))).symm) f (h ()))).symm
theorem rangeGam : RationalPointAlgebraicNumbers := fun _ _ _ _ G _ _ _ c => ⟨coeffMemAlgebraicNumbers G c, fun _ _ _ o le s => mapDomainEqDegree G c o le s.1⟩
theorem fEqRange (f : T.R) : f = ∑ j ∈ Finset.range ((T.gam f).natDegree + 1), (T.gam f).coeff j :=
  (gamEqF f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem leAntisymmFderivIdentity : IsIntegralMatrixCondition := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.fderivIdentity (m.valuationBound_12.1 a).1 (m.valuationBound_12.1 a).2) (m.topBound le_rfl),
  fun _ f => ⟨m.valuationBound_12, fun a => ⟨_, _, fun j => ⟨matrixGam f j, gamMembership a j⟩, fEqRange f⟩⟩⟩
theorem gMemH : SubalgebraExpSymCondition := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.intCard fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom injectiveInProof_4
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ KInProof T ⊤ (.range m.z ∪ E) := m.powBoundInProof_5 (S := (KInProof T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ KInProof T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize KInProof T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((SiegelModularVarieties.IntegralClosureBounds.isIntegralIffPolynomial (algebraMap L T.Ω)).2 fun O c =>
    m.xMemO T.ι O (fun y r => c ⟨_, a y r⟩) (m.isIntegralInProof_2 f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (subringSubtype T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.lieEqTop r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => injectiveInProof_4 (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end PureShimura.HeckeFrobenius.P

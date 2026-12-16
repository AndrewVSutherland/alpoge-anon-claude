import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers
import P.IntegralShimuraModels.EtaleCompletions.InvMem
import P.IntegralShimuraModels.EtaleCompletions.TransitionMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.GradedRingModels.subgroupInProof
open Polynomial PureShimura.distLeAdd.T
variable {T : subgroupInProof} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl T.R).injective
theorem injectiveInProof_4 : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) injectiveInProof_4
instance : IsAlgClosed AlgebraicNumbersImpl := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem algebraicNumbers_23 (L : Type) [Field L] [Algebra AlgebraicNumbersImpl L] [Algebra.IsIntegral AlgebraicNumbersImpl L] : Nonempty (L →ₐ[AlgebraicNumbersImpl] ℂ) := ⟨IsAlgClosed.lift⟩
theorem gEqZero_2 (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem fIdentity_2 {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (gEqZero_2 fun x => by rw [map_sub, h, sub_self])
theorem smulInvSmulMulIdentityEq (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.algebraicNumbersIdentity g f (g⁻¹ • x), smul_inv_smul]
theorem mulIdentity_26 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem fIdentity_3 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← mulIdentity_26, mul_inv_cancel, map_one]; rfl
theorem isFractionRingRingEquivOfRingEquivEq (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem matrixInProof_130 (h : T.matrixInProof_16 j f) : T.matrixInProof_16 j (T.ρ g f) := fun s x => by simp only [smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval]; exact h s _
theorem totalDegreeLeC {f' : T.R} {j' : ℕ} (h : T.matrixInProof_16 j f) (h' : T.matrixInProof_16 j' f') : T.matrixInProof_16 (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem diagonalIdentity (h : T.matrixInProof_16 j f) (n : ℕ) : T.matrixInProof_16 (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem matrixAlgebraMap (c : AlgebraicNumbersImpl) : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R c) := fun s x => by simp
theorem fIdentity_14 {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => fIdentity_2 fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem evalIdentity_198 (T : subgroupInProof) : ∃ γ : T.R →ₐ[AlgebraicNumbersImpl] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.grImpl f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, fIdentity_14 fun x s => by simp [e]⟩, fun a b => fIdentity_14 fun x s => by simp [e]⟩, fIdentity_14 fun x s => by simp [e],
    fun a b => fIdentity_14 fun x s => by simp [e]⟩, fun c => fIdentity_14 fun x s => by simp [e]⟩, e⟩
def gam (T : subgroupInProof) : T.R →ₐ[AlgebraicNumbersImpl] T.R[X] := (evalIdentity_198 T).choose
theorem gamIdentity_3 (f : T.R) (x : T.X) (s : ℂˣ) : (T.gam f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (evalIdentity_198 T).choose_spec f x s
theorem gamEqMonomial (h : T.matrixInProof_16 j f) : T.gam f = monomial j f := fIdentity_14 fun x s => by
  rw [gamIdentity_3, eval₂_monomial, mul_comm]; exact h s x
theorem gamEqF (f : T.R) : (T.gam f).eval 1 = f := fIdentity_2 fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (gamIdentity_3 f x 1)
theorem gamIdentity_25 (Φ : T.R →+* T.R) (h : ∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ f)) (f : T.R) : T.gam (Φ f) = (T.gam f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.grImpl f
  simp only [map_sum, Polynomial.map_sum, fun j => gamEqMonomial (a j), fun j => gamEqMonomial (h j _ (a j)), map_monomial]
theorem matrixGam (f : T.R) (j : ℕ) : T.matrixInProof_16 j ((T.gam f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.grImpl f
  simp only [map_sum, fun j => gamEqMonomial (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem gamMembership_2 (h : f ∈ T.aevalEqU A) (j : ℕ) : (T.gam f).coeff j ∈ T.aevalEqU A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← gamIdentity_25 _ fun _ _ => matrixInProof_130]; exact congrArg (fun a => (T.gam a).coeff j) (h g m))
def subgroupRingAut (A : Subgroup T.G) : Subalgebra AlgebraicNumbersImpl T.R where
  carrier := T.aevalEqU A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace AlgebraicNumbersMatrixIntermediate
variable (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem fMembership_2 (i : m.κ) : m.z i ∈ T.aevalEqU m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem lamMembership (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem addBound_15 : T.coeffEqSupport V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem aevalMemDegree (c : m.κ →₀ ℕ) : m.optionEquivLeftEqZero c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.lamMembership V i) _
variable {V}
theorem supportedMembership {c : AlgebraicNumbersImpl} (h : (c : ℂ) ∈ V) : algebraMap AlgebraicNumbersImpl T.R c ∈ m.A V ⊤ := m.addBound_15 V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem powBoundInProof_5 {S : Subring T.R} (c : ∀ c : AlgebraicNumbersImpl, (c : ℂ) ∈ V → algebraMap AlgebraicNumbersImpl T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem topBound_5 : m.A V K ≤ m.A V ⊤ := m.powBoundInProof_5 (fun _ => m.supportedMembership) (m.lamMembership V)
theorem fMembership_3 (h : f ∈ m.A V K) : f ∈ T.aevalEqU m.Γ :=
  m.powBoundInProof_5 (S := (subgroupRingAut m.Γ).toSubring) (fun c _ => (subgroupRingAut m.Γ).algebraMap_mem c) m.fMembership_2 h
theorem valuationBound_12 : f ∈ m.B V A ↔ f ∈ T.aevalEqU A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (subgroupRingAut A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem topBound (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.valuationBound_12.2 ⟨fun g a => m.fMembership_3 h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem xMemO {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  fMemO (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem vMembership {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.powBoundInProof_5 (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem isIntegralElemInProof {m' : T.AlgebraicNumbersMatrixIntermediate} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem isIntegralInProof_41 (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.fMembership_3 b.2 g a).symm)
theorem gamMemTop (h : f ∈ m.A V ⊤) (j : ℕ) : (T.gam f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.powBoundInProof_5 (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.gam : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.supportedMembership a⟩, (map_monomial _).trans (gamEqMonomial (matrixAlgebraMap c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.lamMembership V i⟩, (map_monomial _).trans (gamEqMonomial (m.z1Impl i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem matrixDegree (c : m.κ →₀ ℕ) : T.matrixInProof_16 c.degree (m.optionEquivLeftEqZero c) := fun s x => by
  simp only [optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow, fun i => m.z1Impl i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure subringInProof (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  idealEqLog : (A.subgroupOf m.Γ).Normal
abbrev SubringAlgebraMapCondition (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem haveISubgroupOf (h : A ∈ T.Op) : Finite (m.SubringAlgebraMapCondition A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem haveIOfFiniteMem {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem subringInProof_39 (h : A ∈ T.Op) : ∃ B ≤ A, m.subringInProof B := by
  haveI := m.haveISubgroupOf h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.haveIOfFiniteMem (fun q : m.SubringAlgebraMapCondition A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem intCard {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.subringInProof A ∧ ∀ i, f i ∈ T.aevalEqU A := by
  choose B a b using fun i => T.idealMembership_2 (f i)
  obtain ⟨A, l, h⟩ := m.subringInProof_39 (m.haveIOfFiniteMem B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.aevalEqU m.Γ := by
  obtain ⟨A, l, h⟩ := m.intCard fun n : P.support => P.coeff n
  haveI := m.haveISubgroupOf l.op
  haveI := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.SubringAlgebraMapCondition A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (mulIdentity_26 _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.SubringAlgebraMapCondition A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (mulIdentity_26 _ _ f).symm)
theorem existsMvPolynomialAeval_2 (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.aevalEqU m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem lieEqTop (h : f ∈ T.aevalEqU m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.supportedMembership trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem isIntegralInProof_2 (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.existsMvPolynomialAeval_2 f; isIntegralInProof_11 _ a (fun n => m.lieEqTop (c n).1) b

variable {m} (l : m.subringInProof A) (V)
include l
theorem subringInProof.adjoinLeSubmodule (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.valuationBound_12.2 ⟨fun t k => by
  have := (m.valuationBound_12.1 h).1 _ (l.idealEqLog.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← fIdentity_3 g (T.ρ t _), ← mulIdentity_26 g⁻¹, ← mulIdentity_26 (g⁻¹ * t)]; exact congrArg _ this, m.isIntegralInProof_41 a (m.valuationBound_12.1 h).2⟩
@[reducible] def subringInProof.mulMembership : Group (m.SubringAlgebraMapCondition A) := haveI := l.idealEqLog; inferInstance
@[reducible] def subringInProof.arithmeticActionImpl : letI := l.mulMembership; MulSemiringAction (m.SubringAlgebraMapCondition A) (m.B V A) :=
  haveI := l.idealEqLog
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.adjoinLeSubmodule V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (mulIdentity_26 _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.valuationBound_12.1 f.2).1 _ a))
theorem subringInProof.valuationIdentity_6 : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.adjoinLeSubmodule V g.2 b.2⟩ :=
  haveI := l.idealEqLog; haveI := m.haveISubgroupOf l.op
  ⟨_, l.mulMembership, .ofFinite _, l.arithmeticActionImpl V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem subringInProof.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.aevalEqU m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.adjoinLeSubmodule V a (i s).2⟩ := by
  letI := l.mulMembership; letI := l.arithmeticActionImpl V; haveI := m.haveISubgroupOf l.op
  obtain ⟨q, e⟩ := distLeAdd.T.conj (G := m.SubringAlgebraMapCondition A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem polynomialEqEval {S : Type} [CommRing S] [Algebra AlgebraicNumbersImpl S] (i : S →ₐ[AlgebraicNumbersImpl] T.R) (ψ : S →ₐ[AlgebraicNumbersImpl] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.aevalEqU A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.pts fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.subringInProof_39 o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.valuationBound_12.2 ⟨fun g k => a s g (b k), m.isIntegralInProof_2 _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (smulInvSmulMulIdentityEq g x _)⟩
include m in
theorem spanBound (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[AlgebraicNumbersImpl] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.existsMvPolynomialAeval_2 a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral AlgebraicNumbersImpl (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing AlgebraicNumbersImpl (_ ⧸ M.comap (MvPolynomial.aeval (R := AlgebraicNumbersImpl) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := AlgebraicNumbersImpl)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap AlgebraicNumbersImpl (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := algebraicNumbers_23 (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ AlgebraicNumbersImpl M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem evalIffSupport {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.optionEquivLeftEqZero c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [optionEquivLeftEqZero, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem idealMembership (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.aevalEqU A) (b : f ∈ T.aevalEqU A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.optionEquivLeftEqZero c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.spanBound _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.polynomialEqEval (subgroupRingAut (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.fMembership_2 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.evalIffSupport ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem valuationBoundTransEq (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.aevalEqU A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end AlgebraicNumbersMatrixIntermediate
end PureShimura.GradedRingModels.subgroupInProof

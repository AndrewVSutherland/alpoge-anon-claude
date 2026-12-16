import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesA
import P.IntegralShimuraModels.IntegralExpansions.IteMemCasesOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open MvPowerSeries PureShimura.GradedRingModels IsLocalRing Matrix
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem supportIdentitySumLeSumLe (h : TotalDegreeTopCondition K L N) (l : N ≤ N') : TotalDegreeTopCondition K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem degreeIdentity (h : TotalDegreeTopCondition K L N) : TotalDegreeTopCondition (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem comapIffValuation_19 (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem toRingHomInProof_2 {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : ToMultisetCondition K L (w.comap e.toRingHom) p π t) :
    ToMultisetCondition (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (comapIffValuation_19 e _ _).1 (a y k ((distLeAdd.T.comapIffValuation_8 w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (distLeAdd.T.comapIffValuation_8 w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((distLeAdd.T.comapIffValuation_8 w _ _).2 (by simpa using l))
theorem toRingHomInProof_5 {π : Ω} (h : LieSubtypeCondition K (w.comap e.toRingHom) π) : LieSubtypeCondition (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (distLeAdd.T.comapIffValuation_8 w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (comapIffValuation_19 e _ _).1 (h.2.2.2.1 y k ((distLeAdd.T.comapIffValuation_8 w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem valuationIdentity_13 {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (valuationLtOne_10 x n) y).ne h, by_contra fun n => (small (valuationLtOne_10 y n) x).ne (mul_comm a b ▸ h)⟩
theorem aInProof {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (valuationIffCoeff.1 x).1 b ▸ mul_mem (valuationIffCoeff.1 x).2.2 h
def derivationInProof_63 {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem derivationEqCoeff {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : derivationInProof_63 Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R} {P Q : IntermediateField ℚ ℂ → AlgebraicNumbersImpl → Prop} {f : T.R}
theorem submoduleInProof_399 (h : submoduleInProof_23 V P) (k : ∀ K π, P K π → Q K π) : submoduleInProof_23 V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem submoduleGt_36 (h : submoduleInProof_23 V P) (k : submoduleInProof_23 V Q) : submoduleInProof_23 V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem inrLeValuation (G : TwoFamGenSymData m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.existsMvPolynomialTotalDegree.1
abbrev ex (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) := T.ext Φ.toRingEquiv
theorem algebraicNumbersDistBoundEq (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := isFractionRingRingEquivOfRingEquivEq _ f
theorem distBoundIdentity_17 (a : AlgebraicNumbersImpl) : ex Φ (distBound_5 T a) = distBound_5 T a := (algebraicNumbersDistBoundEq _).trans (congrArg _ (Φ.commutes a))
theorem iffIffValuation : T.ι f ∈ bkImpl Φ w ↔ T.ι (Φ f) ∈ w := algebraicNumbersDistBoundEq (Φ := Φ) f ▸ Iff.rfl
theorem valuationIff_17 : (bkImpl Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := algebraicNumbersDistBoundEq (Φ := Φ) f ▸ distLeAdd.T.comapIffValuation_8 w _ _
theorem wIdentity_22 : bkImpl Φ.symm (bkImpl Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (algebraicNumbersDistBoundEq f)).trans ((algebraicNumbersDistBoundEq _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem toRingHomIdentity_2 (K) (u : Set T.R) : (KInProof T K u).map (ex Φ).toRingHom = KInProof T K (Φ '' u) := by
  rw [KInProof, KInProof, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => algebraicNumbersDistBoundEq f))
  rintro _ ⟨a, -, rfl⟩
  exact distBoundIdentity_17 a
theorem subfieldSubsetClosureMem_2 {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ KInProof T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem applySymmApplySymmApplyApply (h : PbImpl s g Φ) : PbImpl s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.mvPolynomialNeAeval, smul_inv_smul, smul_inv_smul]
theorem reflInProof_2 : PbImpl 1 (1 : T.G) .refl := fun x f => by simp
theorem subEqZeroMatrixMembershipEq (h : PbImpl s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.aevalEqU m'.Γ) : T.ρ γ (Φ f) = Φ f := fIdentity_2 fun x => by
  rw [smulInvSmulMulIdentityEq, h, h, ← T.algebraicNumbersIdentity (g * γ * g⁻¹), a _ k, T.mvPolynomialNeAeval, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem comapMembership_3 (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem valuationLtOne_48 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.aevalIdentity_2 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := distLeAdd.T.valuationLtOne_4 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.vMembership h a a.2
  have : m.aevalIdentity_2 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem mulIdentity_93 (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.z1Impl i s x).trans (by rw [pow_one])
theorem valuationEqOne_33 {x : T.X} (h : m.Pt V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.hDegreeEqE.1.ne ((map_zero _).symm.trans (m.hDegreeEqE.2 _ hc)))
  rw [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (valuationIdentity_13 (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem valuationEqOne_87 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (prodMemF m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.aevalIdentity_3
  exact ⟨c, hc, (chartImpl G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.mvPolynomialIdentity (a := ⟨_, m.aevalMemDegree V c⟩) fun n => (valuationLtOne_48 h n).ne k)⟩
theorem valuationEqOne_22 (u : m.valuationInProof V w) {a : AlgebraicNumbersImpl} (h : V.valuation a.1 = 1) : w.valuation (distBound_5 T a) = 1 :=
  (le1Impl ((u.coeffEqSupport a).2 (valuationIffCoeff.1 h).2.1)).eq_of_not_lt (mt (u.valuationIff_11 a).1 h.not_lt)

theorem uniformPoints_8 : distBound_5 T 0 = 0 := by simp only [distBound_5, map_zero]
theorem distBoundEqOne : distBound_5 T 1 = 1 := by simp only [distBound_5, map_one]
theorem mvPolynomialInProof_42 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) : w.valuation p < 1 := by simpa using (u.valuationIff_11 p).2 (by simpa using inrLeValuation G)
theorem valuationIffAevalIdentity (ge : SubfieldSubringCondition) (G : TwoFamGenSymData m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : toLexInProof m)
    (c : ∀ a (b : AlgebraicNumbersImpl), V.valuation b.1 < 1 → a.1 = algebraMap AlgebraicNumbersImpl T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (onePointSubfield m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.aevalIdentity_2 V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => valuationEqOne_14 _
  have sp : m.aevalIdentity_2 V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (onePointSubfield m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (onePointSubfield m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem sMemEval (ge : SubfieldSubringCondition) (ja : CharZeroMvPolynomialCondition_3) (le : SubringSubCondition) (can : T.EvalIsCompactCondition) (G : TwoFamGenSymData m V p) (G' : TwoFamGenSymData m' V p) (cp : m.DifferentiableExpCondition_2 V) (l : ixImpl m' m g ≤ p + 1)
    (b : PbImpl s g Φ) {a : AlgebraicNumbersImpl} (ha : a.1 = s.1) (u : m'.valuationInProof V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (distBound_5 T a * d ^ T.k) = 1 ∧ submoduleInProof_23 V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.valuationInProof V (bkImpl Φ w) ∧ ToMultisetCondition (KInProof T K (.range m'.z))
        (KInProof T K (.range m'.z ∪ zzImpl m Φ)) w p (distBound_5 T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := valuationEqOne_87 G' u
  obtain ⟨Θ, θ⟩ := polynomialMvPolynomial T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.powBoundInProof_5 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.coeffEqSupport c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (chartImpl G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (chartImpl G ψ hψ).1 c hc k
  have j : ∀ {m : T.AlgebraicNumbersMatrixIntermediate} (G : TwoFamGenSymData m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, arithmeticMemR G c I⟩) = 1 →
      w.valuation (ψ ⟨_, topMembership G I⟩) = 1 := fun {m} G ψ c I h e => (valuationIdentity_13 (h (⟨_, m.aevalMemDegree V c⟩ * onePointSubfield m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can reflInProof_2 b rfl ha I' I (derivationInProof_63 Θ θ.c0) (Matrix.ext fun i j => by
    simp [derivationEqCoeff, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [distBoundEqOne, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have uniformPointsSucc : ∀ i (a : m'.A V ⊤), derivationInProof_63 Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact aInProof (a := T.ι (prodMemF m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [derivationEqCoeff, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, submoduleInProof_399 (le.2 T m' V p G' _ (comapMembership_3 (m' := m) g) (zzImpl m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact subEqZeroMatrixMembershipEq b q (m.fMembership_2 i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := aevalDistinct T.Ω _ _ w _ p G.1 (supportIdentitySumLeSumLe d l) (q w u).1 (mvPolynomialInProof_42 G' u) _ (derivationInProof_63 Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [derivationEqCoeff, θ.cs, coeff_C], subfieldSubsetClosureMem_2 (.inr ⟨I i, rfl⟩), h1 _, fun y y1Impl y2 => by
      obtain ⟨a, b, b1Impl, b2Impl⟩ := (q w u).2 y y1Impl y2
      have := uniformPointsSucc i a
      rw [← b2Impl, Derivation.leibniz] at this
      exact aInProof (u.mvPolynomialIdentity b1Impl) (by simpa using sub_mem this (mul_mem y2 (uniformPointsSucc i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, addBound⟩, zMod_4⟩ := H' e
  exact ⟨fun a => ⟨iffIffValuation.2 (hψ a), valuationIff_17.trans (valuationIffAevalIdentity ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.valuationIff_11 c).2 l) zMod_4 a)⟩, r1, r2, I b, addBound⟩

theorem isIntegralAdjoin (grImpl : FinrankValuationConditionCondition) (normedFieldEqNorm : cardOnePoint) (ge : SubfieldSubringCondition) (ja : CharZeroMvPolynomialCondition_3) (le : SubringSubCondition) : SubmoduleCompletionExplicitCondition_2 := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := applySymmApplySymmApplyApply b
  have valueNeZero_15 : ∀ {P}, submoduleInProof_23 V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (inrLeValuation G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have mvPolynomialInProof_9 : ∀ {w}, m'.valuationInProof V w → ∀ (c : AlgebraicNumbersImpl) d, w.valuation (distBound_5 T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (distBound_5 T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := valuationEqOne_22 u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [distBound_5, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((normedFieldEqNorm T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (normedFieldEqNorm T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [uniformPoints_8]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (grImpl T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : distBound_5 T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap AlgebraicNumbersImpl T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / distBound_5 T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (fIdentity_2 fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, mulIdentity_93, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := sMemEval ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ natDegreeBound ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := valueNeZero_15 d2
    exact (mvPolynomialInProof_9 u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := sMemEval ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (le1Impl (u.int (int i))).eq_of_not_lt (by rw [valuationIff_17, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((mvPolynomialInProof_9 u 1 d d1).symm.trans (by rw [distBoundEqOne, map_one]))
    refine ⟨(valueNeZero_15 d2).elim fun _ ⟨_, a⟩ => wIdentity_22 (Φ := Φ) (w := w) ▸ (a.2 d3).1, submoduleInProof_399 d2 fun K π a => ?_⟩
    have := toRingHomInProof_2 (ex Φ) (a.2 d3).2
    simp only [toRingHomIdentity_2, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, algebraicNumbersDistBoundEq, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := valuationEqOne_33 h.1
  obtain ⟨N, hN⟩ := ((normedFieldEqNorm T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.xMemO (T.ev (s • g • x) : T.R →+* ℂ) V (m'.vMembership h.2.1) (((normedFieldEqNorm T m' V p G').2.1
    (algebraMap AlgebraicNumbersImpl T.R (p : AlgebraicNumbersImpl)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine natDegreeBound ((map_pow _ _ N).trans_le (hN w u (valuationLtOne_10 (u.int (int i)) fun e => H ⟨bkImpl Φ.symm w, ?_, i, ?_⟩)))
      · exact (wIdentity_22 (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (le1Impl (iffIffValuation.2 (u.int (int i)))).eq_of_not_lt (mt valuationIff_17.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (inrLeValuation G)

end PureShimura.IntegralExpansions.P

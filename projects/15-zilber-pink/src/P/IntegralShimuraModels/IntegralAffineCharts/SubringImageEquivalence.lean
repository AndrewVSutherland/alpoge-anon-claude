import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.TraceMulCycleLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.submoduleZMod_5
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion closure)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : FlipCondition D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : valuationSubringInProof p} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem etaleInProof_3 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem isHausdorff (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem existsSubsemiringDepUnits {n : ℕ} {P : IntegralLieConnections.RangeIsAlgClosedCondition R s.N n} {𝒬} {φ : R →+* R'} {g} (h : IntegralLieConnections.subsemiringDep P 𝒬 φ g) (η : R' →+* R'') :
    IntegralLieConnections.subsemiringDep P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (IntegralLieConnections.P.continuousIdentity_2 (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [IntegralLieConnections.continuousInProof_2, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, IntegralLieConnections.P.matrixMembershipIdentity, IntegralLieConnections.RangeIsAlgClosedCondition.ad, IntegralLieConnections.P.continuousIdentity] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, IntegralLieConnections.constantCoeffEqAdd, IntegralLieConnections.constantCoeffEqAdd, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem matrixZModEqOne {n : ℕ} {P : IntegralLieConnections.RangeIsAlgClosedCondition R N n} (ok : P.SubringLamCondition) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : IntegralLieConnections.continuousInProof_2 P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (IntegralLieConnections.continuousInProof_2 P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [IntegralLieConnections.continuousInProof_2, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have varLocalHeight : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.grImpl.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.flipCondition i b
  have e := congrArg (P.d i) (congrFun varLocalHeight b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def auxData (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem aIdentity_63 {f : W.F →+* W.F} (a : S.map f) : f ((auxData S f).symm a) = a := congrArg Subtype.val ((auxData S f).apply_symm_apply a)
theorem inclusionEtale_3 {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (auxData S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (aIdentity_63 a)).symm]
  exact etaleInProof_3 (.of_bijective (auxData S f).symm.bijective) t

theorem expSym_25 {n : ℕ} {a b c : FlipCondition n ℤ} (h : expSym M (a * b) 1) (h' : expSym M (b * c) 1) : expSym M a c := by
  have := expSym_2 (isSymmInProof (expSym_8 (expSym_3 (A := a)) h')) (mul_assoc a b c ▸ expSym_8 h (expSym_3 (A := c)))
  rwa [mul_one, one_mul] at this
theorem invEqOfMulEqOneRightEq (h : C.SrcTgtCoreConditionToRData σ y y' u) (m : 0 < M) : ∃ u', C.SrcTgtCoreConditionToRData σ.symm y' y u' ∧ expSym M (u' M * u M) 1 ∧ expSym M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, expSym_2 (expSym_8 (isSymmInProof (expSym_25 (c M m) (b M m))) expSym_3) (c M m)⟩
theorem existsExpSym_4 (matrixEqExp : PtsCardCarrierCondition) (k : DenEqvCondition D D d α) (h : C.SrcTgtCoreConditionToRData σ y y' u) (e : M' * d ^ 2 ∣ M) (L : PrimesPminLogPminData M') (m : 0 < M) (c : expSym M (u M) 1) :
    ∃ u', C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α y') u' ∧ SrcSubMembershipConstSrcData u u' α α ∧ expSym M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (addIff_2.1 k).2.2.2.2.1
  have := expSym_8 (expSym_3 (A := B)) (isSymmInProof (expSym_2 (expSym_10 h m e) (expSym_4 e c)))
  exact (matrixEqExp D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L expSym_3 (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem isAlgebraicInProof_61 (c : AlgebraicNumbersImpl) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem commuteInProof_17 (h : commuteInProof V σ) : commuteInProof V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem commuteInProof_24 {τ} (h : commuteInProof V σ) (h' : commuteInProof V τ) : commuteInProof V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def subringPadicAlgCl : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) 1 ∧ W.ClosedAppSubAppData σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem aIdentity_111 : a ∈ subringPadicAlgCl W M σ ↔ ∀ Ψ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → W.ClosedAppSubAppData σ u Ψ → Ψ a = a := by
  simp only [subringPadicAlgCl, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem aIdentityMapInvMem (h : a ∈ subringPadicAlgCl W M σ) : a⁻¹ ∈ subringPadicAlgCl W M σ := aIdentity_111.2 fun Ψ y y' u b c e => by rw [map_inv₀, aIdentity_111.1 h Ψ y y' u b c e]
theorem approx (P : W.PrimeSubgroupEquivEtaleLamToData N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem submoduleEqPow_2 (o : W.submoduleInProof_28 O M i S) (ST : S ≤ T) (leRflLtPowSelf : T ≤ W.subringInProof M) (continuousLinearMapProj_3 : b ∈ W.subringInProof M) (g0Impl : b ≠ 0) (infinitePlaceInProof_43 : b ∈ W.toSubringIff (S ⊔ coeffEqSupport W.F O))
    (gi : b⁻¹ ∈ W.toSubringIff (T ⊔ coeffEqSupport W.F O)) (hT : ∀ U, W.toSubringIff (S ⊔ coeffEqSupport W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.submoduleInProof_28 O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.toSubringIff (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); isIntegralIff_4.2 (.of_pow n.succ_pos (isIntegralIff_4.1 (mul_one (h ^ _) ▸ e)))
  have l2Impl := subringBound_7 hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans sBound_4).trans (sLeSubring hI)))
  obtain ⟨m, hm⟩ := l2Impl infinitePlaceInProof_43
  have h1 := mul_mem hI hm
  have hi' := sBoundIsIntegralLe (sup_le_sup_right ST _) hi
  refine ⟨L, leRflLtPowSelf, _, mul_mem hL (mul_mem (pow_mem hL m) continuousLinearMapProj_3), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) g0Impl), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (subringInProof_25 _ _ h1) (l2Impl.trans (subringBound hI h0 (sLeSubring h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ g0Impl]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem mvPolynomialIffMatrix (e : W.F →+* W.F) (c : ∀ a ∈ coeffEqSupport W.F O, e a ∈ coeffEqSupport W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.toSubringIff (W.Z O i)) :
    e a ∈ W.toSubringIff (W.Z O i) := isIntegralSubringMem e (sBound_2 (S := (W.toSubringIff (W.Z O i)).comap e) (fun a m => sBound_4 (le_sup_left (a := coeffEqSupport _ _) (c a m)))
      fun l => Subring.mem_comap.2 (sBound_4 ((f i l).symm ▸ leSupRightSubsetClosureMem l))) h
theorem toSubringMembership_8 (t : W.ClosedAppSubAppData σ u Ψ) (h : commuteInProof V σ) : ∀ a ∈ coeffEqSupport W.F V.toSubring, Ψ a ∈ coeffEqSupport W.F V.toSubring ∧ Ψ.symm a ∈ coeffEqSupport W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := topIffAlgebraicNumbers.1 n
  refine ⟨t.cs c (sNeMass σ c) rfl ▸ supportedMembership ((h _ (isAlgebraicInProof_61 c)).2 m), ?_⟩
  rw [← t.cs (sNeMass σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact supportedMembership ((commuteInProof_17 h _ (isAlgebraicInProof_61 c)).2 m)

variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem isAlgebraicInProof_48 {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem submoduleMatrix_103 (P : W.PrimeSubgroupEquivEtaleLamToData N v) (h : commuteInProof v.V σ) : submoduleMatrix_2 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (isHausdorff (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (isAlgebraicInProof_48 A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (isAlgebraicInProof_48 A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem submoduleMatrix_127 (e : W.S j ≤ S) (h : W.submonoidAbsoluteValue S σ) : submoduleMatrix_2 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.zilberPinkHeightsIdentity b; x ▸ h c (z ▸ e (A.setoidBoundLeRflMem b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem existsIsIntegralCoreCondition (h : submoduleMatrix_2 K σ) (m : y ∈ D.X) : ∃ y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym 3 (u 3) 1 := (C.ex 3 σ valuationSubringLePow.1 valuationSubringLePow.2 (h _ A.fin.2.1)).1 y m
theorem submoduleMatrixToRingHomEq (h : submoduleMatrix_2 K σ) (t : W.ClosedAppSubAppData σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.zilberPinkHeightsIdentity a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem toRingHomBound (h : submoduleMatrix_2 K σ) (t : W.ClosedAppSubAppData σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.setoidBound.2 ⟨⟨submoduleMatrixToRingHomEq A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (evalBoundInProof_2 (S := Ψ.toRingHom.eqLocus (.id _)) (submoduleMatrixToRingHomEq A h t) (t.fx _) _))⟩
theorem factorialMat (h : submoduleMatrix_2 K σ) (L : PrimesPminLogPminData M) (m : a ∈ W.subringInProof M) (r : a ∈ subringPadicAlgCl W M σ) : W.numberFieldHeight σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k expSym_3 e
  rwa [aIdentity_111.1 r Ψ y y' u k c t] at this
theorem finiteToSetEqTopIff (L : PrimesPminLogPminData M) (m : a ∈ W.subringInProof M) (r : W.numberFieldHeight σ M 1 a a) : a ∈ subringPadicAlgCl W M σ := aIdentity_111.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := existsExpSym k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (expSym_2 c' c) e).toPIdentity ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem submoduleMatrix_135 (e : W.S j ≤ S) (h : W.submonoidAbsoluteValue S σ ∨ commuteInProof v.V σ) : submoduleMatrix_2 K σ := h.elim (submoduleMatrix_127 A e) (submoduleMatrix_103 A P)
theorem subringInProof_293 (r : W.subringInProof_54 v.V M j S) (ST : S ≤ T) (etaleLam : (inclusion ST).Etale) (o : W.submoduleInProof_28 v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.submonoidAbsoluteValue T σ ∨ commuteInProof v.V σ → S ≤ subringPadicAlgCl W M σ → T ≤ subringPadicAlgCl W M σ) : W.subringInProof_54 v.V M j T :=
  ⟨r.le.trans ST, etaleInProof_3 r.etaleLam etaleLam, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.distIdentity_6 σ).1 fun c m => h c (ST m),
    fun h _ m => factorialMat A (submoduleMatrix_135 A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => finiteToSetEqTopIff A o.1 (r.idealMembership_2.2.1 n)
      ((r.distIdentity_6 σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem subringInProof_284 (r : W.subringInProof_54 v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.subringInProof_54 v.V M j (subringInProof_25 S b m) :=
  subringInProof_293 A P r (sLeSubring m) (inclusionEtale m n rfl _) (submoduleEqPow_2 r.idealMembership_2 (sLeSubring m) (subringBound m n r.idealMembership_2.2.1 (subringMembership_34 (r.idealMembership_2.2.1 m))) (r.idealMembership_2.2.1 m) n
    (sBound_4 (le_sup_left (a := S) m)) (sBound_4 (le_sup_left (a := subringInProof_25 S b m) (subringMembership_10 m))) fun _ e i => subringBound m n ((le_sup_left.trans sBound_4).trans e) i)
    fun _ _ e => subringBound m n e (aIdentityMapInvMem (e m))
omit A in
theorem valuationEqOne_53 : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem subringInProof_155 : W.subringInProof_54 v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.idealEqLog _).trans A.sBoundLeSupRightLe, ⟨valuationSubringLePow, A.subringBound_2 dvd_rfl, _, A.subringBound_2 dvd_rfl (A.evalBoundValuationSubringMem j), (A.gen j).2.1,
    sBound_4 (le_sup_left (a := W.S j) (A.setoidBound.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.toSubringEqSubring v.V (valuationEqOne_53 P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact sBound_4 (mul_mem (A.toSubringMembership_7 v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, existsIsIntegralCoreCondition A (submoduleMatrix_127 A le_rfl h) m⟩, fun h _ m => factorialMat A (submoduleMatrix_135 A P le_rfl h) valuationSubringLePow
    (A.subringBound_2 dvd_rfl m) (aIdentity_111.2 fun _ _ _ _ _ _ t => toRingHomBound A (submoduleMatrix_135 A P le_rfl h) t m)⟩⟩
end PureShimura.IntegralAffineCharts.submoduleZMod_5

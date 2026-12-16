import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring

theorem algebraicNumbersIdentity_9 (τ : AlgebraicNumbersImpl →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : AlgebraicNumbersImpl, σ c = τ c :=
  (SiegelModularVarieties.F.cardinalInProof AlgebraicNumbersImpl.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem aEqB_17 {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def atTopElim (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, mvPolynomialInProof, w⟩ => ⟨n * k, mul_ne_zero n0 mvPolynomialInProof, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, mvPolynomialInProof, w⟩ => ⟨n * k, mul_ne_zero n0 mvPolynomialInProof, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem sBound_22 : S ≤ atTopElim S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem letIInProof_73 : letI := (inclusion (sBound_22 (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (atTopElim S) := by
  letI := (inclusion (sBound_22 (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem nNeIsIntegral (i : IsIntegral (atTopElim S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (sBound_22 (S := S))).toAlgebra
  haveI := letIInProof_73 (S := S)
  haveI : IsScalarTower S (atTopElim S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem inclusionIdentity_4 {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : atTopElim S →+* k, ε'.comp (inclusion sBound_22) = ε := by
  letI := (inclusion (sBound_22 (S := S))).toAlgebra
  haveI := letIInProof_73 (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem valuationSubringEqOne_2 {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {σ τ : ℂ ≃+* ℂ} {y y' y'' : MatrixMvPolynomialCondition D.n ℝ} {u u' : ℕ → FlipCondition D.n ℤ} {M : ℕ} {K : dualNumber}
theorem invEqOfMulEqOneRightEq (h : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ w, C.SrcTgtCoreConditionToRData σ.symm y' y w ∧ ∀ N, 0 < N → expSym N (w N * u N) 1 ∧ expSym N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, expSym_2 (expSym_8 (expSym_2 (B := w' N * w N * u N) ?_ ?_) expSym_3) (c N n)⟩⟩
  · simpa using expSym_8 (isSymmInProof (c N n)) (expSym_3 (A := u N))
  · simpa [mul_assoc] using expSym_8 (expSym_3 (A := w' N)) (b N n)
theorem yEqArithmeticAction (h : C.SrcTgtCoreConditionToRData σ y y' u) (h' : C.SrcTgtCoreConditionToRData σ y y'' u') (m : 0 < M) (e : expSym M (u M) (u' M)) : ∃ γ ∈ D.subMembership M, y'' = arithmeticAction γ y' := by
  obtain ⟨γ, k, a, b⟩ := existsSubMembershipY h h'
  obtain ⟨w, -, c⟩ := invEqOfMulEqOneRightEq h
  refine ⟨γ, subMembershipIff.2 ⟨(subMembershipIff.1 k).1, expSym_2 ?_ (expSym_2 (expSym_8 (isSymmInProof (expSym_2 e (b M m))) expSym_3) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using expSym_8 (expSym_3 (A := γ.1)) (isSymmInProof (c M m).2)
theorem intermediateFieldMatrix.at (h : intermediateFieldMatrix C σ M) (l : PrimesPminLogPminData M) (m : y ∈ D.X) : ∃ y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := existsExpSym a l.1 l.2 m; ⟨y', w, c, expSym_2 d b⟩
theorem reflGtOne (m : y ∈ D.X) : C.SrcTgtCoreConditionToRData (.refl ℂ) y y fun _ => 1 := by simpa [arithmeticActionEqEval] using reflGt (C := C) (one_mem _) m
theorem intermediateFieldMatrix.reflImpl : intermediateFieldMatrix C (.refl ℂ) M := ⟨_, _, _, reflGtOne (mem_connectedComponentIn D.mem), expSym_3⟩
theorem intermediateFieldMatrix.symm (h : intermediateFieldMatrix C σ M) (l : PrimesPminLogPminData M) : intermediateFieldMatrix C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := invEqOfMulEqOneRightEq a
  ⟨_, _, w, c, expSym_2 (by simpa using expSym_8 (expSym_3 (A := w M)) (isSymmInProof b)) (d M l.1).1⟩
theorem intermediateFieldMatrix.trans (h : intermediateFieldMatrix C σ M) (h' : intermediateFieldMatrix C τ M) (l : PrimesPminLogPminData M) : intermediateFieldMatrix C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using expSym_8 d b⟩
theorem intermediateFieldMatrix.mulIdentity_10 (h : intermediateFieldMatrix C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : intermediateFieldMatrix C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, expSym_2 (expSym_10 a m l) (expSym_4 l b)⟩
theorem submoduleMatrix_2.symm (h : submoduleMatrix_2 K σ) : submoduleMatrix_2 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem submoduleMatrix_2.trans (h : submoduleMatrix_2 K σ) (h' : submoduleMatrix_2 K τ) : submoduleMatrix_2 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem submoduleMatrix_37 [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : submoduleMatrix_2 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem commuteInProof.symm (h : commuteInProof V σ) : commuteInProof V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem commuteInProof.trans (h : commuteInProof V σ) (h' : commuteInProof V τ) : commuteInProof V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace DetIdentityAlgAlgebraicNumbersToData
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {u₀ : FlipCondition D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem topBound_20 : W.toSubringIff (S ⊔ coeffEqSupport W.F ⊤) ≤ atTopElim (W.toSubringIff S) := fun a h => by
  have : S ⊔ coeffEqSupport W.F ⊤ ≤ W.toSubringIff (atTopElim S) := sup_le (sBound_22.trans sBound_4) (powLeAdd_2 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (atTopElim S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact nNeIsIntegral (isIntegralSBoundLe this h)
theorem inclusionIdentity_5 (ε : S →+* ℂ) : ∃ ε' : W.toSubringIff (S ⊔ coeffEqSupport W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans sBound_4)) = ε := by
  obtain ⟨ε₁, rfl⟩ := aEqB_17 (φ := inclusion (sBound_4 (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := inclusionIdentity_4 ε₁
  exact ⟨ε₂.comp (inclusion topBound_20), rfl⟩
theorem topBound_24 : W.B ⊤ M i ≤ atTopElim (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := topBound_20 (S := W.Z O i) (sBoundIsIntegralLe (sBound_2 le_sup_right fun l => le_sup_left (a := W.Z O i) (leSupRightSubsetClosureMem l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem topBound_25 (l : S ≤ S' ⊔ coeffEqSupport W.F O) : atTopElim S ≤ S' ⊔ coeffEqSupport W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (supportedMembership (O := ⊤) (c := (n : AlgebraicNumbersImpl)⁻¹) trivial)) (sup_le_sup_left (algebraicNumbersAlgebraMapLe le_top) _ (l h))
theorem ClosedAppSubAppData.c (h : W.ClosedAppSubAppData σ u Ψ) (c : AlgebraicNumbersImpl) : Ψ (algebraMap _ _ c) = algebraMap _ _ (sNeMass σ c) := h.cs c _ rfl
theorem ClosedAppSubAppData.c' (h : W.ClosedAppSubAppData σ u Ψ) (c : AlgebraicNumbersImpl) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (sNeMass σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem ClosedAppSubAppData.toSubringIff (h : W.ClosedAppSubAppData σ u Ψ) (d : commuteInProof V σ) : Ψ a ∈ W.toSubringIff (W.Z V.toSubring i) ↔ a ∈ W.toSubringIff (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), commuteInProof V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (sNeMass σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.toSubringIff (W.Z V.toSubring i), Ψ a ∈ W.toSubringIff (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    isIntegralSubringMem Ψ.toRingHom fun s m => sBound_4 (sBound_2 (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (powLeAdd_2 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := coeffEqSupport _ _) (supportedMembership ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (leSupRightSubsetClosureMem l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem ClosedAppSubAppData.B (h : W.ClosedAppSubAppData σ u Ψ) (d : commuteInProof V σ) (l : PrimesPminLogPminData M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.toSubringIff d)
theorem numberFieldHeight.continuousAtGt {u₁ : FlipCondition D.n ℤ} (h : W.numberFieldHeight σ M u₀ a a') (e : expSym M u₁ u₀) : W.numberFieldHeight σ M u₁ a a' := fun y y' w z m c => h y y' w z m (expSym_2 c e)
theorem numberFieldHeight.mulIdentity_10 (h : W.numberFieldHeight σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.numberFieldHeight σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (expSym_2 (expSym_10 k m l) (expSym_4 l c))
theorem PrimeSubgroupEquivEtaleLamToData.aevalEqU {N p : ℕ} {v : valuationSubringInProof p} (P : W.PrimeSubgroupEquivEtaleLamToData N v) [FiniteDimensional ℚ K] (d : commuteInProof v.V σ) : submoduleMatrix_2 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem PrimeSubgroupEquivEtaleLamToData.isUnitIffEval {N p : ℕ} {v : valuationSubringInProof p} (P : W.PrimeSubgroupEquivEtaleLamToData N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
namespace FinFiniteDimensionalAlgebraicData
theorem aIdentity_50 (h : W.ClosedAppSubAppData σ u Ψ) (k : submoduleMatrix_2 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.zilberPinkHeightsIdentity b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.setoidBound (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact evalBoundInProof_2 (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem existsIsIntegralCoreCondition (k : submoduleMatrix_2 K σ) : intermediateFieldMatrix C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem submoduleMatrix_193 (l : W.S j ≤ S) (h : W.submonoidAbsoluteValue S σ) : submoduleMatrix_2 K σ :=
  haveI := A.fin.1; submoduleMatrix_37 fun a => let ⟨c, e, _, w⟩ := A.zilberPinkHeightsIdentity a; e ▸ h c (w ▸ l (A.setoidBoundLeRflMem a))
theorem algebraMapInProof_51 (c : AlgebraicNumbersImpl) : W.numberFieldHeight σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (sNeMass σ c)) := fun _ _ _ _ m _ e =>
  (A.algebraMapMemSubring e.1 c).toPIdentity e ▸ A.algebraMapMemSubring (C.wf _ _ _ _ m).2.1 _
theorem factorialMat (l : 0 < M) (m : a' ∈ W.subringInProof M)
    (h : ∀ y z, W.subringInProof_10 y a z → ∃ y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) u₀ ∧ W.subringInProof_10 y' a' (σ z)) : W.numberFieldHeight σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := yEqArithmeticAction k' k l (expSym_2 c' (isSymmInProof c))
  exact A.subringArithmeticAction_2 g m e'
theorem reflInProof_3 (l : 0 < M) (m : a ∈ W.subringInProof M) : W.numberFieldHeight (.refl ℂ) M 1 a a := A.factorialMat l m fun _ _ e => ⟨_, _, reflGtOne e.1, expSym_3, e⟩
theorem aIdentity_58 (k : submoduleMatrix_2 K σ) (m : C.SrcTgtCoreConditionToRData σ y y' u) (l : 0 < M) (h : W.numberFieldHeight σ M (u M) a a') (h' : W.numberFieldHeight σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.maxIdentity (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, e3Impl⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := existsExpSym m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → expSym Q (w Q) (u Q) := fun Q d =>
    expSym_2 (expSym_10 n (mul_pos l q.1) d) (expSym_2 (expSym_4 d g) (isSymmInProof (expSym_10 m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.toPIdentity ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).intermediateFieldGt (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (e3Impl (by simpa using this)))
theorem subringIff_21 (k : submoduleMatrix_2 K σ) (l : PrimesPminLogPminData M) (m : intermediateFieldMatrix C σ M) : ∃ u Ψ, W.ClosedAppSubAppData σ u Ψ ∧ ∀ a ∈ W.subringInProof M, ∀ a', W.numberFieldHeight σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.aIdentity_58 k m l.1 ((c.lv M l a).2 e) (h.continuousAtGt g), fun h => h ▸ ((c.lv M l a).2 e).continuousAtGt (isSymmInProof g)⟩⟩
theorem subringIff_24 (k : submoduleMatrix_2 K σ) (l : PrimesPminLogPminData M) : ∃ T : Subring W.F, ∀ a ∈ W.subringInProof M, a ∈ T ↔ W.numberFieldHeight σ M 1 a a := by
  by_cases m : intermediateFieldMatrix C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.subringIff_21 k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem actAIdentity (k : submoduleMatrix_2 K σ) (l : PrimesPminLogPminData M) (m : a ∈ W.S j) : W.numberFieldHeight σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.aIdentity_50 c k m ▸ (c.lv M l a).2 (A.subringBound_2 l.2 m) y y' u z q expSym_3 e
theorem aInProof_3 (l : PrimesPminLogPminData M) (m : intermediateFieldMatrix C σ M) (m' : intermediateFieldMatrix C τ M) (e : a'' ∈ W.subringInProof M) (h : W.numberFieldHeight σ M 1 a a') (h' : W.numberFieldHeight τ M 1 a' a'') :
    W.numberFieldHeight (σ.trans τ) M 1 a a'' := A.factorialMat l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using expSym_8 c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem derivationInProof_5 (k : submoduleMatrix_2 K σ) (l : PrimesPminLogPminData M) (m : intermediateFieldMatrix C σ M) (e : a' ∈ W.subringInProof M) (h : W.numberFieldHeight σ M 1 a a') : W.numberFieldHeight σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.subringIff_21 k.symm l (m.symm l)
  have := A.aInProof_3 l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (reflGtOne q.1) expSym_3 q).symm
theorem submoduleToSubring (n : V.valuation N = 1) (l : PrimesPminLogPminData M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.submoduleInProof_28 V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.subringBound_2 l.2) inf_le_left), _, A.subringBound_2 l.2 (A.evalBoundValuationSubringMem j), (A.gen j).2.1,
    sBound_4 (le_sup_left (a := S) (h (A.setoidBound.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.toSubringEqSubring V n).le).trans fun _ ⟨n, u⟩ => ⟨n, sBound_4 u⟩) (inf_le_right.trans (sLeSubring _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ subringInProof_25 _ _ (sBound_4 (A.toSubringMembership_7 V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (sBound_4 (A.toSubringMembership_7 V)) u⟩
theorem valuationEqOne_28 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.setoidBoundLeRflMem_2 l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.mulIdentity_257 j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, evalBoundInProof_2 A.setoidBoundLeRflMem A.setoidBoundLeRflMem_2 P⟩ * ⟨_, (A.setoidBound.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [DetIdentityAlgAlgebraicNumbersToData.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem vMembership_4 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.submoduleInProof_28 O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.Pt y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := inclusionIdentity_5 ε
  have b : W.B ⊤ M (W.i j) ≤ W.toSubringIff (S ⊔ coeffEqSupport W.F ⊤) := inf_le_right.trans (sBoundIsIntegralLe (A.sBoundLeSupRightLe.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := algebraicNumbersIdentity_9 (ε.comp ((algebraMap AlgebraicNumbersImpl W.F).codRestrict _ fun c => sBound_4 (le_sup_right (a := S) (supportedMembership trivial))))
  obtain ⟨T, m, q⟩ := A.valuationEqOne_28 j
  obtain ⟨y, u⟩ := A.pts M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.valueNeZero_12 j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans sBound_4)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, sBoundIsIntegralLe (supLeSupRightIsFormLe le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, sBoundIsIntegralLe (sup_le_sup_left (algebraicNumbersAlgebraMapLe le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.evalLePow (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), sBoundIsIntegralLe (supLeSupRightIsFormLe le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem valuationStrictBound_4 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.submoduleInProof_28 O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.Pt y (σ.symm.toRingHom.comp ε) →
    intermediateFieldMatrix C σ M ∧ ∀ a ∈ S, W.numberFieldHeight σ M 1 a a) : ∃ y, W.Pt y ε := by
  obtain ⟨σ, y, u⟩ := A.vMembership_4 ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.zModIff
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem existsSupLeFinrankBound {ε : S →+* ℂ} (h : W.Pt y ε) : ∃ ε' : ↥(S ⊔ coeffEqSupport W.F O) →+* ℂ, ∀ y', W.Pt y' ε → W.Pt y' ε' := by
  have k := polynomialEqEval h.zModIff (sup_le h.le (powLeAdd_2 (O := O) fun c _ => (A.algebraMapMemSubring h.zModIff c).zModIff))
  refine ⟨_, fun y' h' => .submoduleEqTop (((k.finrankBound _).toPIdentity h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.algebraMapMemSubring h.zModIff c).toPIdentity (k.finrankBound le_sup_right ⟨_, c, m, rfl⟩) ▸ A.algebraMapMemSubring h'.zModIff c
theorem subMembershipIff_7 {ε : S →+* ℂ} (lv : PrimesPminLogPminData M) (l : S ≤ W.subringInProof M) (f : W.B O M (W.i j) ≤ S ⊔ coeffEqSupport W.F O) (h : W.Pt y ε) :
    W.Pt y' ε ↔ ∃ γ ∈ D.subMembership M, y' = PureShimura.arithmeticAction γ y := by
  obtain ⟨ε', k⟩ := A.existsSupLeFinrankBound (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.valueNeZero_12 j) ((k y h).finrankBound (topBound_24.trans (topBound_25 f))) ((k y' h').finrankBound _),
    fun ⟨γ, m, e⟩ a => e ▸ A.subringArithmeticAction_2 m (l a.2) (h a)⟩
end FinFiniteDimensionalAlgebraicData
end DetIdentityAlgAlgebraicNumbersToData

theorem mvPolynomialEqAeval : SubmoduleCondition_6 := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.vMembership_4 ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).toPIdentity (e ▸ A.lamBound_11 h.zModIff a), fun h => A.valuationStrictBound_4 ε le_rfl
    (A.submoduleToSubring (valuationSubringEqOne_2 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) valuationSubringLePow le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.subMembershipIff_7 valuationSubringLePow (A.subringBound_2 dvd_rfl) ((A.idealEqLog _).trans A.sBoundLeSupRightLe)⟩, fun V M S ε r => ⟨fun h => A.valuationStrictBound_4 ε r.le r.idealMembership_2 fun σ y u => ?_,
    fun y y' => A.subMembershipIff_7 r.idealMembership_2.1 r.idealMembership_2.2.1 r.full⟩⟩
  · have k : submoduleMatrix_2 K σ := submoduleMatrix_37 fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.setoidBoundLeRflMem a⟩).toPIdentity (A.lamBound_11 u.zModIff a))).symm.trans (h _ a rfl)
    exact ⟨A.existsIsIntegralCoreCondition k, fun a => A.actAIdentity k valuationSubringLePow⟩
  · have k : W.submonoidAbsoluteValue S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).toPIdentity (A.algebraMapMemSubring u.zModIff c))).symm.trans (h _ c rfl)
    exact ⟨(r.distIdentity_6 σ).1 k, (r.distIdentity_6 σ).2 (.inl k)⟩

end PureShimura.IntegralAffineCharts

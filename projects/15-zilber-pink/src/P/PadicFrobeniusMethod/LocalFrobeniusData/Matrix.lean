import P.PadicFrobeniusMethod.LocalFrobeniusData.IsRegularDiagonal
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPolynomial
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : PadEtaleLamMvPolynomialMvPowerData p W m}
theorem idealBound_8 (h : IsRegularIsAdicCompleteCondition p O) (q : (idealValuationSubring p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (isHausdorff h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (isUnitInProof_3 h q k).dvd⟩
variable (w : valuationSubringInProof_5 p W)
include w
theorem existsInductionOnEmpty_2 (mvPolynomialSubring : IsHausdorffCondition) (un : IsIntegralComapCondition) {φ} (o : PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → PadEtaleLamMvPolynomialMvPowerData p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, MvPolynomialIsHomogeneousCondition U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (idealValuationSubring p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), PrimeAlgebraicNumbersCondition p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, q1Impl, q2Impl⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((mvPolynomialSubring p W m U w).1 _ _ c) ψ (j.comp z) Q a.self q1Impl (q2Impl.trans
      (le_antisymm (fun _ u => PureShimura.FrobeniusLifts.atomBound j u) fun r u => mem_span_singleton.2 (o.inrBound a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem existsZModIsOfFinAddOrder (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) {t : Fin m → R}
    (etaleLam : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ idealValuationSubring p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, distLeAdd (idealValuationSubring p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : IsRegularIsAdicCompleteCondition p O) (q : (idealValuationSubring p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.mvPowerSeries_2, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := etaleLam
  obtain ⟨n, a, b, e1, e2⟩ := epImpl _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := idealValuationSubring p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := idealValuationSubring p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (idealSpan_2 (z.comp x)) (idealSpan_2 ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((isUnitInProof_2 pa.2 isUnit_one (by simpa using mapDvdIsSaturatedDvd (y.comp x) (finsuppEqS.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : MvPolynomialTotalDegreeCondition e (3 * M)}
  {κ : FlipCondition D.n (expAevalIdentity p)}
theorem powDivisibility_4 {E₀} (r : SubmoduleMatrixCondition e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : matrixPowerSeries e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ finiteIndexInProof Γ', SubmonoidExistsSingleCondition N a' κ ξ finiteIndexInProof Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ finiteIndexInProof Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, finiteIndexInProof, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := submonoidClosure r c m m' o t
    have := powerSeriesIff e.ι (k ξ finiteIndexInProof _ ⟨α, y, o, t⟩)
    rwa [unfoldSearchProcedureGt, RingHom.comp_id] at this
theorem elimMapPow {ξ finiteIndexInProof Γ} (h : SubmonoidExistsSingleCondition N a' κ ξ finiteIndexInProof Γ) : matrixPowerSeries e N a a' κ (.id _) ξ finiteIndexInProof Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  aDvdB _ (by rw [unfoldSearchProcedureGt, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem xIdentity_51 (w : SubringCountableCondition) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : distLeAdd (idealValuationSubring p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (submoduleInProof_18.existsMatrixLift e m).elim fun _ l => ((submoduleInProof_18.phiReplace e m l).etaleLam _ _ (valuationSubringInProof_3 w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => submoduleInProof_18.subSelfZeroMem x (a.t i)).unique ⟨h, k⟩ ⟨submoduleInProof_18.subSelfZeroMem x, fun _ => rfl⟩
def IsMaximalCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, IsRegularIsAdicCompleteCondition p O →
  (idealValuationSubring p O).IsMaximal → matrixPowerSeries e N a a' κ j x x' Γ → PrImpl e a' j x'
theorem valuationSubringToLoc_2 (w : SubringCountableCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : ProdSymCondition) (nb : mulIdentityEqMatrix) (rtImpl : LogHeightCondition) : IsMaximalCondition := submoduleAbsLeGt nb <| submoduleAbsLeGt rtImpl <|
    langSilvermanConjectureCanonical fun D _ p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have valuationSubringInProof_3 := valuationSubringInProof_3 w e.toLoc
  obtain ⟨B, _, i, y, b1Impl, b2Impl, b3Impl, b4Impl⟩ := toAffinePoint p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ mvPolynomialIsHomogeneous ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ (mvPolynomialEval_4 a'.etaleLam)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => valuationSubringInProof_3.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : supportSup e := ⟨B, i.comp C, fun l => i (X l), b1Impl, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨z1Impl, rfl⟩, -⟩ := b4Impl O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun z1Impl _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := uIdentity_6 valuationSubringInProof_3 mvPolynomialSubring U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using existsZModIsOfFinAddOrder valuationSubringInProof_3 epImpl cl a'.etaleLam (xIdentity_51 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun b3Impl (X l)) z pa q Empty.elim
    (fun finiteIndexInProof _ => ∃ ξ Γ', SubmonoidExistsSingleCondition (a := a) N a' κ ξ finiteIndexInProof Γ') 1 (fun f k => by
      have := powDivisibility_4 rtImpl c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ finiteIndexInProof Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k finiteIndexInProof _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v valuationSubringInProof_3.2.1.2 (isUnitInProof_3 valuationSubringInProof_3.2.1 valuationSubringInProof_3.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.jjImpl v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.jjImpl z') g).symm
def matrixInProof_59 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
  ∀ (U : supportSup e) x x₂ Γ, AddSubgroupDiffDifferentiableData a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.mvPowerSeries_2, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → SubmonoidExistsSingleCondition N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem intermediateFieldBound (isHomogeneousIdentity : SubgroupEquivMatrixCondition) (on : SubringPullCondition_2) : matrixInProof_59 := submoduleAbsLeGt isHomogeneousIdentity <| submoduleAbsLeGt on <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ on _ isHomogeneousIdentity M countableMvPolynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (isHomogeneousIdentity M countableMvPolynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (ringHomCompAssocEq s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, oneMemPow, -, -, -, powBoundInProof_18⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existsSubMembership_2 (fun _ => existsSingleNormNonneg k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [eIdentity_3 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (matrixEqv l k₁ t))
    ⟨matrixEqv l k₂ t₂, M, countableMvPolynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.continuousAtGt (isSymmInProof s2), z, s, monoInProof_7 (isSymmInProof s2) t₂⟩
    M countableMvPolynomial a₁ m₁ M countableMvPolynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [mulIdentity_6, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18] at v₂
  refine elimMapPow ⟨algebraMapIffMul γ, _, ofRealIdentity_14 cd hb' k, subMembershipAddIff k, ?_, E₁, E₂, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ v₁, v₂, ?_⟩
  · have := expSym_7 (iffSubZeroCastOne.1 k₁.2.2) (expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_127 γ) (isSymmInProof t2)) (matrixIdentity_17 (p := p) (algebraMapIffMul γ) α ▸ s2))
    rwa [mul_assoc, mulEqOne_4 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : subringInProof_4 e => x * idealEqFinrank α⁻¹) w₂
    simp only [castEqMatrix, Matrix.mul_assoc, mulEqOne_7 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional

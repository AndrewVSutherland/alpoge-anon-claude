import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.AlgebraicIndependentIntermediate
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def pderivGt (n : Type) : ZmultiplesCarrier n →ₗ[ℚ] V n := (AddMonoidHom.mk' (existsEncArr : ZmultiplesCarrier n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem singleInProof_4 (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : existsEncArr (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (singleInProof_4 i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (singleInProof_4 i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (existsEncArr a) = L' (existsEncArr a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem existsBasisFunProd_3 (f : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (existsEncArr a) = existsEncArr (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = existsEncArr (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ pderivGt n) (g := pderivGt n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem natDegreeNeEval_2 {Ω : Matrix n n ℂ} (h : subringMvPolynomial Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, mapsToIdentity Ω a = P a :=
  h.algebraMapEqAeval.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem submoduleEqM {Ω : Matrix n n ℂ} (h : subringMvPolynomial Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ mapsToIdentity Ω (existsEncArr a) = N' *ᵥ mapsToIdentity Ω (existsEncArr a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := natDegreeNeEval_2 h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem isHomogeneousMemAlgebraMap {a : ZmultiplesCarrier (Fin g)} : existsEncArr a ∈ addSubgroupInProof g ↔ a ∈ submoduleInProof_19 (Fin g) := RingAutSumUpdateOfMemTheory.addSubgroupIff_2.trans PadicAlgClRingAutTheory.submoduleIff_7.symm
theorem uniformPoints_19 {b : V (Fin g)} (m : b ∈ addSubgroupInProof g) : ∃ a, existsEncArr a = b := by
  obtain ⟨l, rfl⟩ := RingAutSumUpdateOfMemTheory.addSubgroupIff_2.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem rEqZero {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem aEqZero_15 {a : ZmultiplesCarrier (Fin g)} (m : ∀ q : ℚ, q • a ∈ submoduleInProof_19 (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => rEqZero fun q => (m q).1 i trivial) (funext fun i => rEqZero fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ addSubgroupInProof h)
def subfieldInProof_2 (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → mapsToIdentity W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → toLexInProof (Fin h) 4 → Q} {τ : ZmultiplesCarrier (Fin h) →+ T} {π : ZmultiplesCarrier (Fin g) →+ G} {ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem ackMembership (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem sMemEval (valFderiv : AddSubgroupMatrixCondition_3) (alg : CharZeroFamCondition) (canonicalHeights_4 : TypCondition) (B : Base Λ u) (s : subringMvPolynomial Ω) (s' : subringMvPolynomial W) (pts : MvPolynomialAevalCondition e W x τ ρ) (hπ : ∀ a, (mapsToIdentity Ω (existsEncArr a), π a) ∈ u)
    (hΛ : ∀ a, mapsToIdentity Ω a ∈ Λ → a ∈ addSubgroupInProof g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : AddSubgroupMatrixWIdentityData Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (t3Impl : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (univPiFinset : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, mapsToIdentity W (existsEncArr (ψ a)) = N *ᵥ mapsToIdentity Ω (existsEncArr a)) (hk : ∀ a, π a = 0 → ψ a ∈ submoduleInProof_19 _) :
    ∃ F : G →+ T, subfieldInProof_2 u W ρ N F ∧ CoeffEvalCondition y (x ∘ F) := by
  obtain ⟨P, hP⟩ := natDegreeNeEval_2 s
  obtain ⟨P', hP'⟩ := natDegreeNeEval_2 s'
  have surjectiveMulVec : ∀ z, ∃ b, mapsToIdentity W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ addSubgroupInProof h, mapsToIdentity W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := uniformPoints_19 (hΛ v m)
    exact ⟨_, isHomogeneousMemAlgebraMap.2 (hk a (ackMembership B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', sumSubtypeAddSumSubtype, tendstoGtAtTop, -, r1⟩ := valFderiv g h Λ W N s' lt
  have nz : ∀ z, sumSubtypeAddSumSubtype z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := surjectiveMulVec (N *ᵥ z)
    obtain ⟨κ, mvPolynomialInProof, k1Impl⟩ := r1 z b hb
    rw [k1Impl]
    exact smul_ne_zero mvPolynomialInProof (s'.valueNeZero_10 (by decide) (by decide) b)
  have polynomialMvPolynomial_3 : ∀ z b t, mapsToIdentity W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, sumSubtypeAddSumSubtype z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, k1Impl⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := pts.val t b a
    exact ⟨κ * c, by rw [k1Impl, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ sumSubtypeAddSumSubtype y t0 tendstoGtAtTop (fun z => ⟨t1 z, nz z⟩) t2 t3Impl fun z k mvPolynomialInProof m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := uniformPoints_19 (hΛ _ m)
    have e1 : existsEncArr ((k : ℚ)⁻¹ • a) = v := ((pderivGt _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • existsEncArr a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 mvPolynomialInProof)])
    rw [← hP, ← e1]
    exact (polynomialMvPolynomial_3 _ _ _ (hN _) (pts.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → mapsToIdentity W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.gEqInl p
    obtain ⟨b₀, h₀⟩ := surjectiveMulVec (N *ᵥ z₀)
    obtain ⟨κ, mvPolynomialInProof, k1Impl⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := pts.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, k1Impl, inv_smul_smul₀ mvPolynomialInProof])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => pts.inj (by
    obtain ⟨z, m⟩ := B.gEqInl p
    obtain ⟨w, m'⟩ := B.gEqInl q
    obtain ⟨b, hb⟩ := surjectiveMulVec (N *ᵥ z)
    obtain ⟨b', hb'⟩ := surjectiveMulVec (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, canonicalHeights_4 g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 univPiFinset ⟨sumSubtypeAddSumSubtype, tendstoGtAtTop, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := surjectiveMulVec (N *ᵥ z)
  exact polynomialMvPolynomial_3 z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : subringMvPolynomial Ω) (s' : subringMvPolynomial W) (hπ : ∀ a, (mapsToIdentity Ω (existsEncArr a), π a) ∈ u) (hΛ : ∀ a, mapsToIdentity Ω a ∈ Λ → a ∈ addSubgroupInProof g)
    (hN : ∀ a, mapsToIdentity W (existsEncArr (ψ a)) = N *ᵥ mapsToIdentity Ω (existsEncArr a)) (hk : ∀ a, ψ a ∈ submoduleInProof_19 _ → π a = 0) {F : G →+ T} (hF : subfieldInProof_2 u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := natDegreeNeEval_2 s
  obtain ⟨P', hP'⟩ := natDegreeNeEval_2 s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => aEqZero_15 fun q => isHomogeneousMemAlgebraMap.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := existsBasisFunProd_3 ψ
  obtain ⟨M, hM⟩ := existsBasisFunProd_3 χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.gEqInl p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : mapsToIdentity W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (existsEncArr a)) = N *ᵥ P (existsEncArr a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (existsEncArr a)) = existsEncArr a
    rw [hL, hM]
    exact congrArg existsEncArr (LinearMap.congr_fun hχ a)) v
  have e3Impl := hF _ p _ m e1
  rw [z, map_zero] at e3Impl
  have e4 := (QuotientAddGroup.eq_zero_iff _).1 e3Impl.symm
  obtain ⟨a, ha⟩ := uniformPoints_19 e4
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at e4
  rw [← hP] at m
  exact (ackMembership B m (hπ _)).trans (hk _ (isHomogeneousMemAlgebraMap.1 e4))

theorem starIdentity (B : Base Λ u) (s : subringMvPolynomial Ω) (hπ : ∀ a, (mapsToIdentity Ω (existsEncArr a), π a) ∈ u) (hΛ : ∀ a, mapsToIdentity Ω a ∈ Λ → a ∈ addSubgroupInProof g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (h : ∀ b, (M *ᵥ mapsToIdentity Ω (existsEncArr b), π (a b)) ∈ u) (b : ZmultiplesCarrier (Fin g)) : mapsToIdentity Ω (existsEncArr (a b)) = M *ᵥ mapsToIdentity Ω (existsEncArr b) := by
  obtain ⟨P, hP⟩ := natDegreeNeEval_2 s
  obtain ⟨D, hD⟩ : ∃ D : ZmultiplesCarrier (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ mapsToIdentity Ω (existsEncArr b) - mapsToIdentity Ω (existsEncArr (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ pderivGt _ - pderivGt _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (existsEncArr b)) - existsEncArr (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ addSubgroupInProof g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := uniformPoints_19 (m b)
  have c0 : c = 0 := aEqZero_15 fun q => isHomogeneousMemAlgebraMap.1 (by
    have e1 : existsEncArr (q • c) = D (q • b) := ((pderivGt _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (pderivGt _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end CanonicalHeights.P.AlgebraicIndependentIntermediate

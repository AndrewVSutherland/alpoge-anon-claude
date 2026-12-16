import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckMonoLeft
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.FderivIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.AckSuccSuccAck
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SupIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory
section
open PureShimura MvPolynomial NeIffEvalMvPolynomialTheory U.idealMvPowerSeries
variable {n r M R R' : ℕ} {L : LieLattice n} {J J' : Fin n → ℝ} {θ : Fin r → FrameMatrix L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem iffCardForm : ProjectiveModel L J θ Λ R ζ ↔ MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J) (complexDimension L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (isFormIff L).1 (c i), fun j f hf => e j f ((isFormIff L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (isFormIff L).2 (e i), fun j f hf => g j f ((isFormIff L).1 hf)⟩, p, q, s, t⟩⟩
theorem subMembershipIffModel : ProjectiveModel L J θ (congruenceSubgroup L J M) R ζ ↔ ModelInProof L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem mvPolynomialCastLe (h : ProjectiveModel L J θ Λ R ζ) (l : R ≤ R') : ProjectiveModel L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, TotalDegreeCondition R P → TotalDegreeCondition R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem coneIdentity_46 (m : J ∈ hermitianDomain L J') (h : ProjectiveModel L J θ Λ R ζ) : ∃ θ', ProjectiveModel L J' θ' Λ R ζ ∧ cone L J' θ' = cone L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J') (complexDimension L J') (fun _ => Λ) θ' 0 R ζ ∧
      rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ := by
    rw [← connectedComponentInEqEq L m, ← isPreconnectedIsPreconnectedEq L m]
    exact ⟨θ, iffCardForm.1 h, rfl⟩
  exact ⟨θ', iffCardForm.2 p, q⟩
theorem pairInProof_26 (m : J ∈ hermitianDomain L J') (h : Pair L J Λ M R) : Pair L J' Λ M R := by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h
  obtain ⟨carrierInProof, b1Impl, b2Impl⟩ := coneIdentity_46 m b
  obtain ⟨θ', c1, c2⟩ := coneIdentity_46 m (subMembershipIffModel.2 c)
  rw [subMembershipIdentity_4 (connectedComponentInEqEq L m)] at c1
  exact ⟨r, r', carrierInProof, θ', g, ζ, Z, a, b1Impl, subMembershipIffModel.1 c1, fun y u => by rw [b2Impl, c2]; exact d y ((connectedComponentInEqEq L m).ge u)⟩
theorem comapDistinct {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩

end
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 NeIffEvalMvPolynomialTheory U.idealMvPowerSeries MvPolynomial

theorem rStrictBound_2 (R : ℕ) : R < A 1 R := lt_ack_right 6 R
theorem submoduleSubfield_3 (R : ℕ) : R ≤ A 1 R := (lt_ack_right 6 R).le
attribute [local irreducible] A
theorem pairInProof_24 {n M R R' : ℕ} {L : LieLattice n} {J Λ} (h : Pair L J Λ M R) (l : R ≤ R') : Pair L J Λ M R' :=
  let ⟨r, r', Θ, θ, g, ζ, Z, a, b, c, d⟩ := h; ⟨r, r', Θ, θ, g, ζ, Z, a, mvPolynomialCastLe b l, subMembershipIffModel.1 (mvPolynomialCastLe (subMembershipIffModel.2 c) l), d⟩
section
variable {D : Dt} {M k r j N m c : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (memPts D.n)}
theorem triv (z : ContainsSpecialLinearImpl c) : submonoidEnd_2 D M (k * j) (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) (D.subMembership M) 0 ∧
    matrixInProof_9 c (X (.inr none) : MvPolynomial (Fin r ⊕ Option (Fin 0)) ℂ) ∧ subringMvPolynomial_3 (X (.inr none)) D (fun _ (_ : Fin 1) => (Fin.elim0 : Fin 0 → ℂ)) θ j :=
  ⟨⟨⟨fun _ a => a.elim0, fun _ _ => ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun _ _ => Function.injective_of_subsingleton _, le_rfl,
    fun _ h => iff_of_true h fun _ _ => Subsingleton.elim _ _, fun _ => ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _⟩⟩,
    ⟨(totalDegree_X _).trans_le (le_trans (by decide) z), fun μ => leTransPolynomial z (by rw [coeff_X']; split_ifs <;> simp)⟩,
    fun _ _ _ _ _ _ => by simp [SepSmulRightInjectiveTheory.ev], 0, fun _ _ => (norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (zero_mul _).ge⟩
theorem addBound_254 (z : ContainsSpecialLinearImpl c) (l : r + j + m ≤ c) (l' : k ≤ c) :
    ∃ n, k * (j + 1) + n ≤ A 1 c ∧ Nonempty (Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) := by
  have : mulIdentity (cardGt z) r 0 := ⟨show r ≤ c by omega⟩
  have : mulIdentity (cardGt z) j 0 := ⟨show j ≤ c by omega⟩
  have : mulIdentity (cardGt z) m 0 := ⟨show m ≤ c by omega⟩
  have : mulIdentity (cardGt z) k 0 := ⟨l'⟩
  exact ⟨Fintype.card ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)), containsSpecialLinearIntermediate z _, ⟨(Fintype.equivFin _).symm⟩⟩
variable (M0 : 0 < M) (M3Impl : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : mvPolynomialInProof_2.submoduleInProof_3 D M θ k)
include M0 M3Impl B wt
theorem starIdentity (coeffIffRange : mvPolynomialInProof_154) (re : IsOfFinAddOrderLinearIndependent) (minpolyIdentity : ContainsSpecialLinearSubMembership) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.subMembership M ≤ D.subMembership 1) (j0Impl : 0 < j) (z : ContainsSpecialLinearImpl c)
    (l : r + j + m ≤ c) (l' : k ≤ c) (valueEqZero_14 : ElimCardValuationSubringCondition c (· ∈ addSubgroupLam D.X θ)) {u : _ → Fin N → Fin m → ℂ} {q Φ} (p : matrixInProof_9 c Φ)
    (c1 : submonoidEnd_2 D M (k * j) u Γ q) (pMemIdeal : subringMvPolynomial_3 Φ D u θ j) : Pair D.L D.y₀ Γ M (A 20 (A 1 c)) := by
  obtain ⟨c2, p2, powBoundInProof⟩ := triv (D := D) (M := M) (k := k) (j := j) (θ := θ) z
  have toAffinePoint : 65536 ≤ A 1 c := Nat.le_trans z (submoduleSubfield_3 c)
  obtain ⟨ζ, minpolyIdentity⟩ := minpolyIdentity (A 1 c) toAffinePoint
  have finsuppStrictBound : 0 < k * (j + 1) := Nat.mul_pos wt.1 j.succ_pos
  obtain ⟨n₁, l₁, ⟨e₁⟩⟩ := addBound_254 (𝒯 := 𝒯) z l l'
  obtain ⟨n₂, l₂, ⟨e₂⟩⟩ := addBound_254 (𝒯 := 𝒯) (j := j) (m := 0) z (by omega) l'
  obtain ⟨Θ, c3Impl, ofNatCond⟩ := @minpolyIdentity D Γ (c1.2.2.1.trans le) (k * (j + 1)) _ (_) (fun y => toSubmoduleInProof 𝒯 j (θ y) (u y q)) n₁ e₁ finsuppStrictBound l₁
    (coeffIffRange D M k r θ 𝒯 M0 M3Impl B wt one j N m u Γ q Φ c j0Impl z l valueEqZero_14 p c1 pMemIdeal)
    (re D M k r θ 𝒯 M0 M3Impl B wt one j N m u Γ q j0Impl c1)
  obtain ⟨θ', ofNatCond_2, dvdRflAlg⟩ := @minpolyIdentity D (D.subMembership M) le (k * (j + 1)) _ (_) (fun y => toSubmoduleInProof 𝒯 j (θ y) Fin.elim0) n₂ e₂ finsuppStrictBound l₂
    (coeffIffRange D M k r θ 𝒯 M0 M3Impl B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 _ c j0Impl z (by omega) valueEqZero_14 p2 c2 powBoundInProof)
    (re D M k r θ 𝒯 M0 M3Impl B wt one j 1 0 (fun _ _ => Fin.elim0) _ 0 j0Impl c2)
  refine ⟨n₂, n₁, Θ, θ', e₁.symm ∘ Prod.map id (Sum.map id Fin.elim0) ∘ e₂, ζ, _, e₁.symm.injective.comp ((Function.injective_id.prodMap
    (Function.injective_id.sumMap (Function.injective_of_subsingleton _))).comp e₂.injective), c3Impl, subMembershipIffModel.1 ofNatCond_2,
    fun y u => ⟨ofNatCond y u, (dvdRflAlg y u).trans (congrArg _ (funext fun x => funext fun i => ?_))⟩⟩
  simp only [Function.comp, Equiv.apply_symm_apply]
  obtain ⟨p, a | a⟩ := e₂ i
  exacts [rfl, a.elim0]
theorem evalEqFderiv (jt : SubMembershipContainsSpecialLinear) (sh : SubMembershipRelIndexCondition) {F : ℕ → ℕ} {R R' : ℕ} (Q : CanonicalModels.SubgroupSubgroupOfCarrier F D R) (h : R ≤ R') (v : InvariantKernel.MatrixZModCondition D Γ R') (le : Γ ≤ D.subMembership M)
    (i0 : Γ.relIndex (D.subMembership M) ≠ 0) (z : ContainsSpecialLinearImpl c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.existsFderivContDiff D, ∃ (u : _ → Fin (Γ.relIndex (D.subMembership M)) → Fin m → ℂ), ∃ o, submonoidEnd_2 D M (k * j) u Γ o :=
  sh D M (k * j) _ Γ le M3Impl i0 (fun n f => Q.dim R' h Γ _ n f v)
    (jt D M k r θ 𝒯 M0 M3Impl B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (jt : SubMembershipContainsSpecialLinear) (sh : SubMembershipRelIndexCondition) (smImpl : SubmoduleAevalConditionCondition) (coeffIffRange : mvPolynomialInProof_154) (re : IsOfFinAddOrderLinearIndependent) (minpolyIdentity : ContainsSpecialLinearSubMembership) {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R)
    (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.subMembership M ≤ D.subMembership a) (Q : CanonicalModels.SubgroupSubgroupOfCarrier F D ((monoMvPolynomial g b).mvPolynomialInProof_3 1)) (ixImpl : Index D.L D.y₀ Γ R)
    (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2) (n2Impl : k ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2) (valueEqZero_14 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 9) (· ∈ addSubgroupLam D.X θ)) :
    Pair D.L D.y₀ (Γ ⊓ D.subMembership M) M ((monoMvPolynomial g b).mvPolynomialInProof_3 99) := by
  obtain ⟨T, t1, t2⟩ := ixImpl.2
  obtain ⟨i0, i1Impl⟩ := comapDistinct (Λ := D.subMembership M) fun γ u => t2 γ (((PureShimura.L.canonicalHeights D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 i1Impl
  have v := InvariantKernel.J.maxIdentity (D := D) PureShimura.L.canonicalHeights M0
  rw [inf_eq_left.2 (le 3 M3Impl)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.subMembership M) (D.subMembership M) (D.subMembership 3) inf_le_right (le 3 M3Impl)
  obtain ⟨j, argInProof⟩ : ∃ j, j = A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) := ⟨_, rfl⟩
  have j0Impl : 0 < j := (Nat.zero_le _).trans_lt ((rStrictBound_2 _).trans_eq argInProof.symm)
  have : mulIdentity (monoMvPolynomial g b) M 0 := ⟨l⟩
  have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨l'⟩
  have : mulIdentity (monoMvPolynomial g b) r 2 := ⟨n1⟩
  have : mulIdentity (monoMvPolynomial g b) k 2 := ⟨n2Impl⟩
  have : mulIdentity (monoMvPolynomial g b) j 3 := ⟨argInProof.le.trans (specialisesElim g b 2 1 le_rfl)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 3 := subgroupEquivEval _ _ _
  obtain ⟨m, m1, u, q, comapIffValuation⟩ := evalEqFderiv M0 M3Impl B wt jt sh Q (R' := (monoMvPolynomial g b).mvPolynomialInProof_3 3) (monoMvPolynomial g b).up ⟨inf_le_right.trans (le 3 M3Impl),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (i1Impl.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((monoMvPolynomial g b).factorialBoundIdentity 2) (subgroupEquivEval _ _ _) n1 n2Impl argInProof.ge
  generalize (Γ ⊓ D.subMembership M).relIndex (D.subMembership M) = N at u q comapIffValuation i1Impl
  have : mulIdentity (monoMvPolynomial g b) N 0 := ⟨i1Impl.trans t1⟩
  have a2 : (monoMvPolynomial g b).mvPolynomialInProof_3 4 * (k * j + 1) ^ D.n ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 9 := subgroupEquivEval _ _ _
  have : mulIdentity (monoMvPolynomial g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((monoMvPolynomial g b).succImpl 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 12 := subgroupEquivEval _ _ _
  have a4Impl : r + j + m ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := subgroupEquivEval _ _ _
  have ackBound_2 : F ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 12 := ((monoMvPolynomial g b).succImpl 1).ge.trans (monoMvPolynomial g b).up
  obtain ⟨Φ, u', q', p1, c1, pMemIdeal⟩ := smImpl D M k r θ 𝒯 M0 M3Impl B wt j N m u _ q _ ((monoMvPolynomial g b).factorialBoundIdentity 12) a3
    (CanonicalModels.subgroupClosureMono (Q.gen _ le_rfl M ⟨M0, M3Impl, subgroupEquivEval _ _ _⟩) ackBound_2) (P.eqvAddSubmonoid valueEqZero_14 (monoMvPolynomial g b).up) comapIffValuation
  have e : A 20 ((monoMvPolynomial g b).mvPolynomialInProof_3 12) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := (specialisesElim g b 12 3 le_rfl).trans (monoMvPolynomial g b).up
  have e' : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 15) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 16 := (specialisesElim g b 15 1 le_rfl).trans (monoMvPolynomial g b).up
  exact pairInProof_24 (starIdentity M0 M3Impl B wt coeffIffRange re minpolyIdentity one (le 1 (one_dvd M)) j0Impl ((monoMvPolynomial g b).factorialBoundIdentity 15) a4Impl (subgroupEquivEval _ _ _) (P.eqvAddSubmonoid valueEqZero_14 (monoMvPolynomial g b).up)
    ⟨p1.1.trans e, fun μ => impOfNatLe_2 (p1.2 μ) e⟩ c1 pMemIdeal) ((specialisesElim g b 16 3 e').trans (monoMvPolynomial g b).up)
end
theorem evalEqZero : LamSurjectiveCondition_2 := fun jt sh smImpl coeffIffRange re minpolyIdentity F ok al n L J M s m sl M0 M3Impl l Γ ixImpl => by
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 0) J m
  rw [← subMembershipIdentity_4 (connectedComponentInEqEq L j1Impl)]
  refine pairInProof_26 j1Impl ?_
  replace ixImpl : Index L J' Γ s := by
    unfold Index at ixImpl ⊢
    rwa [unfoldEqInProof_7 (connectedComponentInEqEq L j1Impl)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨(monoMvPolynomial g b).factorialBoundIdentity 1, subgroupZMod_6 1, j2Impl⟩
  have lv : subringInProof M ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨M0, M3Impl, l.trans (o 1)⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  have e2 := (monoMvPolynomial g b).succImpl 1
  have u0 : subfieldInProof_4 ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2 := (ok.grImpl.1.pairIdentity _).trans e2.ge
  obtain ⟨n1, ⟨k, n2Impl, -, mvPolynomialInProof, isHomogeneousIdentity, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : mulIdentity (monoMvPolynomial g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.subalgebraIdentity_3 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.grImpl D D α 0 M M _ sd sd lv lv a1 (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have valueEqZero_14 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 9) (· ∈ addSubgroupLam D.X ((S.C D).θ M)) := P.eqvAddSubmonoid ((((logDet.subringLinearMap (s := monoMvPolynomial g b) (P.eqvAddSubmonoid gp u0)).comp _
    (fun x => (x, x)) _).continuousAtGt fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((monoMvPolynomial g b).up (by decide))
  have B := ((S.C D).base M M0 M3Impl).1
  have auImpl := fun γ => ((PureShimura.L.canonicalHeights D M).1 γ).1
  have le : ∀ a, a ∣ M → D.subMembership M ≤ D.subMembership a := fun a d γ u =>
    ((PureShimura.L.canonicalHeights D a).1 γ).2 ⟨(auImpl γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((auImpl γ u).2 i j)⟩
  have wt : mvPolynomialInProof_2.submoduleInProof_3 D M ((S.C D).θ M) k := ⟨mvPolynomialInProof, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨AutomorphicForms.P.powGtMem (AddRightCommCompHasStrictFDerivAtTheory.subringGtMvPolynomial isHomogeneousIdentity p).1 e, fun γ u y v => by
    rw [e y v, e _ ((auImpl γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (AddRightCommCompHasStrictFDerivAtTheory.subringGtMvPolynomial isHomogeneousIdentity p).2 γ u y v⟩⟩⟩
  exact pairInProof_24 (mid M0 M3Impl B wt jt sh smImpl coeffIffRange re minpolyIdentity g b one le (al D _ sd).1 ⟨ixImpl.1, ixImpl.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩ (l.trans (o 0))
    (subgroupZMod_6 0).1 (n1.trans u0) (n2Impl.trans u0) valueEqZero_14) (G.mvPolynomialBound_9 g ok.grImpl.2 s b)

end PureShimuraBounds.SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory

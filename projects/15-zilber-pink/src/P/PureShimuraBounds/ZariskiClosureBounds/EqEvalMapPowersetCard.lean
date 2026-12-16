import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.ZariskiClosureBounds.SupportSynthInstance
import P.PureShimuraBounds.ZariskiClosureBounds.Flat
import P.PureShimuraBounds.ZariskiClosureBounds.Small

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.M.SupportMonomialToHomPermTheory
open PureShimura PureShimura.GradedRingModels.subgroupInProof PureShimuraBounds.K PureShimuraBounds.K.R PureShimuraBounds.K.P AckLeAckLtAckRightTheory MvPolynomial Function
open GradedRingModels (subgroupInProof)
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem colLeSpan : ContainsSpecialLinearCardCondition := IsComplToBilinCondition.colLeSpan ForAllDataInProof.wIdentity_2 ForAllDataInProof.detIdentity_2 ForAllDataInProof.algebraicIndependentAlgebraic_2 ForAllDataInProof.intermediateFieldInProof_11 ForAllDataInProof.intermediateFieldInProof_10
theorem powBoundMvPolynomial_2 (g : submoduleCompletion F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ casesZero F R := powBoundInProof_5 g (n := 99) h R
theorem aevalIdentity_797 (x : T.X) (P : MvPolynomial m.κ AlgebraicNumbersImpl) : aeval (inlEqPow m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem impGcongrSubset (h : submoduleAddSubmonoid m n f) (l : n ≤ R) : submoduleAddSubmonoid m R f := h.imp fun _ q => ⟨matrixInProof_46 q.1 l, q.2⟩
theorem impModel (h : SubringMonoCondition m n f) (l : n ≤ R) : SubringMonoCondition m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => impGcongrSubset (q.2.2.1 i) l, q.2.2.2⟩
theorem modelInProof_43 (h : modelInProof_2 m n) (l : n ≤ R) : modelInProof_2 m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem modelInProof_13 (h : modelInProof_2 m R) (j : ℕ) : modelInProof_2 m (A j R) := modelInProof_43 h (nBound_7 j le_rfl)
theorem mvPolynomialIff_20 : f ∈ T.aevalEqU m.Γ ↔ ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem natDegreeEqQ {Q : Polynomial T.R} {p : MvPolynomial m.κ AlgebraicNumbersImpl → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ AlgebraicNumbersImpl), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem matrixMvPolynomial_5 {σ : Type} (h : 1 ≤ n) : matrixInProof_9 n (0 : MvPolynomial σ AlgebraicNumbersImpl) := C_0 (σ := σ) (R := AlgebraicNumbersImpl) ▸ matrixMvPolynomial_4 (subringCard h)
theorem elimPolynomial {L : Type} [CommRing L] [Nontrivial L] [Algebra AlgebraicNumbersImpl L] (h : SubringMonoCondition m n f) (ψ : T.R →ₐ[AlgebraicNumbersImpl] L) : subsemiringMvPolynomial n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := natDegreeEqQ c (matrixMvPolynomial_5 ((c 0).elim fun _ u => oneLeR (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((evalEqAeval_9 ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (evalEqAeval_9 ..).2.trans_ne (a.map _).ne_zero⟩
theorem generalPositionEqOne (m : T.AlgebraicNumbersMatrixIntermediate) : ∃ ξ : T.X, GeneralPositionImpl ξ := by
  have : Algebra.FiniteType AlgebraicNumbersImpl (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := existsInjective (k := AlgebraicNumbersImpl) (B := (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ AlgebraicNumbersImpl, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt gEqZero_2 T.hNeInProof_2.1)
  obtain ⟨c, u, v⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.pts w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.existsMvPolynomialAeval_2 f
  obtain ⟨q, -, -, rfl⟩ := natDegreeEqQ (p := fun _ => True) (fun i => (mvPolynomialIff_20.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using aevalEqZero_6 (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (evalEqAeval_9 ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem matrixAeval_13 {P : MvPolynomial m.κ AlgebraicNumbersImpl} (h : P.IsHomogeneous j) : T.matrixInProof_16 j (aeval m.z P) := fun s x => by
  simp only [← aevalIdentity_797, show inlEqPow m (s • x) = s.1 • inlEqPow m x from funext fun i => (m.z1Impl i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem gamEqAeval (P : MvPolynomial m.κ AlgebraicNumbersImpl) (j : ℕ) : (T.gam (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, gamEqMonomial (matrixAeval_13 (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem multiplicativeIff (h : subsemiringMvPolynomial n m.z f) : (T.gam f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (subMembershipIff_4 (ψ := T.gam) (LeftInverse.injective gamEqF)).2 h
  refine natDegreeLeD_11 o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.gam ∘ m.z) : _ →ₐ[AlgebraicNumbersImpl] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, gamEqAeval,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem topGt_6 (h : submoduleAddSubmonoid m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.supportedMembership ((ForAllDataInProof.denIsIntegral R _ (algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.lamMembership V i) _)
theorem botGt_3 (h : SubringMonoCondition m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.valuationBound_12.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, distLeAdd.T.isIntegralInProof_11 _ q (fun i => topGt_6 (c i) p a b V v) e⟩
theorem cardEqNatDegree (h : subsemiringMvPolynomial n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, subsemiringMvPolynomial n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[AlgebraicNumbersImpl] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (evalEqAeval_9 (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.fMembership_2 i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem maxIdentity (h : subsemiringMvPolynomial n m.z f) : ∃ A, HeckeFrobenius.subringInProof m A ∧ f ∈ T.aevalEqU A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := cardEqNatDegree h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (mulIdentity_26 ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.intCard fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem sumMemUniv_2 {σ τ : Type} [Fintype σ] [Fintype τ] (b : ContainsSpecialLinearImpl R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, SubmoduleMatrixCondition ℂ R a (c x)) (k : ℕ) : subsemiringMvPolynomial (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨s⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨t⟩
  have : mulIdentity (sAImpl b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (subgroupEquivEval (sAImpl b) _ 1)⟩
  exact liftMatrixIff (aevalIdentity_145 b (instMulIdentityMax s) (instMulIdentityMax t) (subgroupEquivEval (sAImpl b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (natDegreeNeEval_2 (sAImpl b) 8)
    fun x => h x.1 ()) ()
variable (h : modelInProof_2 m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, subsemiringMvPolynomial R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) AlgebraicNumbersImpl) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | matrixInProof_9 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := generalPositionEqOne m
  have e : ∀ P : MvPolynomial _ AlgebraicNumbersImpl, aeval (Sum.elim (inlEqPow m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := detLog h.1 h.2.1 colLeSpan c h.2.2.2.2.2 (a := inlEqPow m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [aevalIdentity_797, map_eq_zero_iff _ g] at y; rw [aevalIdentity_797, y, map_zero]) (fun i => (subMembershipIff_4 g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem rangeGt_17 : ElimCardValuationSubringCondition (A 25 R) (· ∈ Set.range fun x => (inlEqPow m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : mulIdentity (sAImpl b) _ 0 := ⟨h.2.1⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨c⟩
  have := (logDet.subringLinearMap (s := sAImpl b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ AlgebraicNumbersImpl // matrixInProof_9 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (valuationSubringInProof.subringLinearMap (s := sAImpl b) (aevalGt_3 Q.2.1)).comp
  have : ElimCardValuationSubringCondition (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (inlEqPow m) ∧
    ∀ Q : {Q : MvPolynomial _ AlgebraicNumbersImpl // matrixInProof_9 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := aMembership_2 (sAImpl b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.intCard u
  obtain ⟨x', e⟩ := m.polynomialEqEval (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := subgroupRingAut B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.fMembership_2 i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[AlgebraicNumbersImpl] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.pts _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [inlEqPow] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem existsMvPolynomialAlgebraicNumbers (r : subsemiringMvPolynomial R m.z f) (a : f ∈ T.aevalEqU m.Γ) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, matrixInProof_9 (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.matrixInProof_16 j f → P.IsHomogeneous j := by
  have b := h.1
  have : mulIdentity (sAImpl b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := mvPolynomialIff_20.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.gam f).support, homogeneousComponent j P) := by
    refine (gamEqF f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← gamEqAeval, e]; rfl
  have D := (logDet.subringLinearMap (s := sAImpl b) (rangeGt_17 h (u := fun _ : Unit => f) (subgroupEquivEval (sAImpl b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .productSubmodules))
  obtain ⟨Q, s, t, v⟩ := rep (bAImpl b 27) (nBound_7 _ h.2.1) (aMembership_2 (sAImpl b) 27 (h := D)) (P := map (algebraMap AlgebraicNumbersImpl ℂ) _) (nBound_7 _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (multiplicativeIff r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, aevalIdentity_797, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, matrixInProof_46 s (submoduleSubfield 19 27 R).le, fIdentity_2 fun x => (v (_, _) ⟨x, rfl⟩).trans (aevalIdentity_797 ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [gamEqMonomial d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem replaceCardCoe (r : subsemiringMvPolynomial R m.z f) : SubringMonoCondition m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := cardEqNatDegree r
  obtain ⟨ξ, g⟩ := generalPositionEqOne m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (nBound_7 _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, matrixMvPolynomial_5 (starIdentity (bAImpl h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : subsemiringMvPolynomial (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact sumMemUniv_2 (bAImpl h.1 11) (nBound_7 11 h.2.1) (nBound_7 11 d) (c := fun x : s => T.ev ξ x) (fun x => mulIdentityValuationSubring h.1 h.2.1 ((subMembershipIff_4 g).2 (q _ x.2))) _
  rw [subMembershipIff_4 g, submoduleSubfield] at k
  obtain ⟨P, u, v, -⟩ := existsMvPolynomialAlgebraicNumbers (modelInProof_13 h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [submoduleSubfield] at u
  exact ⟨P, u, v⟩
omit h
variable (g : submoduleCompletion F)
include g
theorem mulIdentityNBound : SubringMatrixCondition_5 (casesZero F) := fun _ _ _ _ R b p q _ _ _ u v => impMatrix_2 (K.R.mulIdentityNBound b p q (subgroupEquivEval (sAImpl b) _ 0) u v) (powBoundMvPolynomial_2 g R 18)
theorem coeffIdentity_23 : CardConditionCardCondition F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.coeffIdentity_23 b s ForAllDataInProof.flat t h p a (((monotoneIterateOfIdLeLtAckRight_2 (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem existsAddSubgroup : AddSubgroupMatrixCondition_2 (casesZero F) := fun _ _ R h _ _ _ c r => eqvAddSubmonoid (rangeGt_17 h c fun i => elimPolynomial (r i) (.id _ _)) (powBoundMvPolynomial_2 g R 25)
theorem existsNeZeroInjective : GeneralPositionMatrixCondition (casesZero F) := fun _ _ R h _ => ⟨fun _ a r => impModel (replaceCardCoe h ((subMembershipIff_4 a).1 (liftMatrixIff r ()))) (powBoundMvPolynomial_2 g R 75), fun s =>
  ⟨fun _ => impMatrix_2 (mulIdentityValuationSubring h.1 h.2.1 (elimPolynomial s _)) (powBoundMvPolynomial_2 g R 11), botGt_3 s, fun _ _ _ a => (existsMvPolynomialAlgebraicNumbers h (elimPolynomial s (.id _ _)) a).imp fun _ u =>
    ⟨matrixInProof_46 u.1 (powBoundMvPolynomial_2 g R 46), u.2.1⟩, maxIdentity (elimPolynomial s (.id _ _))⟩⟩

end PureShimuraBounds.M.SupportMonomialToHomPermTheory

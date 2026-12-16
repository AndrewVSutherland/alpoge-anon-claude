module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepHi
import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepSupported

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem depEqCoeff (z : Pt p ι S) (v : elimInr dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem evalIdentity_5 {z z' : Pt p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [depEqCoeff, depEqCoeff]; exact DepWittVectorTheory.wittVectorIffCoeff.1 (h _) _ v.2
theorem subfieldIdentity (φ : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    φ (ev K dep z Q) = ev K dep (Pt.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [depEqCoeff, Pt.map]
theorem Pt.addIdentity_41 (f : S →+* S') (x y : Pt p ι S) :
    Pt.map f (x + y) = Pt.map f x + Pt.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem Pt.wittVectorIdentity_4 (f : S →+* S') (z : ι → ℤ) : Pt.map f (wittVector_2 p S z) = wittVector_2 p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem wittVectorIdentity_2 (z : Pt p ι S) (l : ι) :
    WittVector.truncate (dep l) (Pt.map (ev K dep z : idealMvPowerSeries K dep →+* S) (aevalIdentity p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  DepWittVectorTheory.wittVectorIffCoeff.2 fun j h => by
    simp [Pt.map, DepWittVectorTheory.aevalIdentityIdentity h, DepWittVectorTheory.elimInrDep_4]; exact depEqCoeff _ _
theorem depEqQ (Q : idealMvPowerSeries K dep) : ev K dep (aevalIdentity p dep K) Q = Q := by
  simp [ev, DepWittVectorTheory.aevalIdentityEqZero]
theorem depEqConstantCoeff (Q : idealMvPowerSeries K dep) : ev K dep (0 : Pt p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem wittVectorIdentity_5 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittVector_2 p S z l) = WittVector.truncate n (wittVector_2 p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [wittVector_2, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
    simp only [WittVector.map_coeff, DepWittVectorTheory.wittVectorIffCoeff.1 e j hj]
theorem wittVectorIdentity_8 (z : ι → ℤ) (l : ι) : (wittVector_2 p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem pderivIdentity_2 (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) : D p K I Q = (isRelPrimeBind p dep K Q).coeff I := rfl
private theorem Pt.hIdentity {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : Pt p ι A) : Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := rfl
private theorem Pt.toFunEqZero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Pt.map f (0 : Pt p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem aevalIdentityIdentity_34 {A B : Type} [CommRing A] [CommRing B] (f : idealMvPowerSeries A dep →+* idealMvPowerSeries B dep)
    (hf : ∀ v, f (X v) = X v) : Pt.map f (aevalIdentity p dep A) = aevalIdentity p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [Pt.map, aevalIdentity, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem depEqMvPolynomial_2 (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero, MvPolynomial.algebraMap_apply]
private theorem depIdentity_5 (y : Pt p ι S) (R : idealMvPowerSeries K dep) :
    ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [depEqCoeff, Pt.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem depEqAlgebraMap_5 (φ : idealMvPowerSeries K dep →ₐ[K] S) : (φ : idealMvPowerSeries K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def evalEqZero (x η : Pt p ι S) : idealMvPowerSeries (idealMvPowerSeries K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem depIdentity_57 (x η : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    evalEqZero dep K x η (isRelPrimeBind p dep K Q) = ev K dep (x + η) Q := by
  rw [isRelPrimeBind, subfieldIdentity, Pt.addIdentity_41, Pt.hIdentity, show ((evalEqZero dep K x η : idealMvPowerSeries (idealMvPowerSeries K dep) dep →+* S).comp C)
    = (ev K dep x : idealMvPowerSeries K dep →+* S) from RingHom.ext fun q => by simp [evalEqZero]]
  refine congr($(evalIdentity_5 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, wittVectorIdentity_2]
  exact congrArg _ (DepWittVectorTheory.wittVectorIffCoeff.2 fun j h => by
    simp only [Pt.map, WittVector.map_coeff, DepWittVectorTheory.aevalIdentityIdentity h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem depIdentity_63 (x η : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (R : idealMvPowerSeries K dep) :
    evalEqZero dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem depIdentity_33 (x η : Pt p ι S) {G : idealMvPowerSeries (idealMvPowerSeries K dep) dep} {s : Finset (ProjectiveVarietiesCondition dep)}
    (hs : G.support ⊆ s) :
    evalEqZero dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, depIdentity_63]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem aevalIdentity_10 (x η : Pt p ι S) (Q : idealMvPowerSeries K dep) {s : Finset (ProjectiveVarietiesCondition dep)}
    (hs : (isRelPrimeBind p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← depIdentity_57, depIdentity_33 _ _ hs]; rfl
private theorem depIdentity_17 (x : Pt p ι S) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    (ev K dep (Pt.map (C : S →+* idealMvPowerSeries S dep) x + aevalIdentity p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [aevalIdentity_10 _ _ Q (Finset.subset_insert I _)]
  simp [depIdentity_5, depEqMvPolynomial_2, coeff_sum, coeff_monomial]
theorem depEqOne : D p K (0 : ProjectiveVarietiesCondition dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := aevalIdentity_10 (aevalIdentity p dep K) 0 Q (Finset.subset_insert 0 (isRelPrimeBind p dep K Q).support)
  simp only [add_zero, depEqQ] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem constantCoeffEqCoeff (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← depEqConstantCoeff (p := p), ← depIdentity_17, Pt.toFunEqZero, zero_add, depEqQ]
theorem mulEqHasAntidiagonal [DecidableEq ι] (I : ProjectiveVarietiesCondition dep) (Q R : idealMvPowerSeries K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [pderivIdentity_2, _root_.map_mul, coeff_mul]
theorem addIdentity_12 [DecidableEq ι] {I a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p I :=
  DepWittVectorTheory.addIdentity_186 ha
theorem depIdentity_23 [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : ProjectiveVarietiesCondition dep | mapDomainEqDegree p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : elimInr dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show mapDomainEqDegree p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem monomialIdentity_34 (I J : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) {s : Finset (ProjectiveVarietiesCondition dep)}
    (hs : (isRelPrimeBind p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← depEqQ (p := p) (D p K I (D p K J Q)), ← depIdentity_17, ← depIdentity_17, Pt.addIdentity_41,
    add_assoc, aevalIdentity_10 _ _ Q hs]
  simp [coeff_sum, depIdentity_5, depEqQ, depIdentity_17, depEqMvPolynomial_2, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem coeffIdentity_147 (I J : ProjectiveVarietiesCondition dep) (R : idealMvPowerSeries K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [pderivIdentity_2, isRelPrimeBind, add_comm, aevalIdentity_10 _ _ R (Finset.subset_insert I _)]
  simp [depIdentity_5, depEqQ, depEqMvPolynomial_2, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem mulEqDepIdentity [Finite ι] [DecidableEq ι] (I J : ProjectiveVarietiesCondition dep) :
    D p K I * D p K J =
      ∑ L ∈ (depIdentity_23 (p := p) (mapDomainEqDegree p I + mapDomainEqDegree p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    monomialIdentity_34 I J Q (Finset.subset_union_right
      (s₁ := (depIdentity_23 (p := p) (dep := dep) (mapDomainEqDegree p I + mapDomainEqDegree p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := addIdentity_12 (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem commuteInProof_19 (I J : ProjectiveVarietiesCondition dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, monomialIdentity_34 _ _ Q subset_rfl, coeffIdentity_147 I J]
theorem mvPolynomialIdentity_45 {A : Type} [CommRing A] (f : K →+* A) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have hptImpl : Pt.map (MvPolynomial.map (MvPolynomial.map f))
      (Pt.map C (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep)) =
        Pt.map C (aevalIdentity p dep A) + aevalIdentity p dep (idealMvPowerSeries A dep) := by
    rw [Pt.addIdentity_41, Pt.hIdentity, map_comp_C, ← Pt.hIdentity, aevalIdentityIdentity_34 _ fun _ => map_X _ _,
      aevalIdentityIdentity_34 _ fun _ => map_X _ _]
  rw [pderivIdentity_2, pderivIdentity_2, ← coeff_map]
  refine congrArg (fun P : idealMvPowerSeries (idealMvPowerSeries A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, isRelPrimeBind, isRelPrimeBind, depEqCoeff, depEqCoeff, ← hptImpl,
      _root_.map_mul]; rfl
theorem depIdentity_13 (y : Pt p ι K) (x : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    ev K dep x (algebraicIndependentEqZero dep K y Q) = ev K dep (Pt.map (algebraMap K S) y + x) Q := by
  rw [algebraicIndependentEqZero, subfieldIdentity, Pt.addIdentity_41, Pt.hIdentity, depEqAlgebraMap_5]
  refine congr($(evalIdentity_5 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, wittVectorIdentity_2]
theorem depEqAlgHom : algebraicIndependentEqZero dep K (0 : Pt p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [algebraicIndependentEqZero, Pt.toFunEqZero, depEqQ]
theorem trdegIdentity_2 (y y' : Pt p ι K) (Q : idealMvPowerSeries K dep) :
    algebraicIndependentEqZero dep K (y + y') Q = algebraicIndependentEqZero dep K y (algebraicIndependentEqZero dep K y' Q) := by
  simp only [algebraicIndependentEqZero]
  rw [subfieldIdentity, Pt.addIdentity_41, Pt.addIdentity_41, Pt.hIdentity, depEqAlgebraMap_5, algebraMap_eq]
  refine congr($(evalIdentity_5 fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, wittVectorIdentity_2]; abel
theorem depIdentity_27 {y y' : Pt p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    algebraicIndependentEqZero dep K y = algebraicIndependentEqZero dep K y' :=
  evalIdentity_5 fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
      simp only [Pt.map, WittVector.map_coeff, DepWittVectorTheory.wittVectorIffCoeff.1 (h l) j hj]
theorem depIdentity_14 (y : Pt p ι K) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    (algebraicIndependentEqZero dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  depIdentity_17 y I Q
theorem depIdentity_38 (y : Pt p ι K) (I : ProjectiveVarietiesCondition dep) (Q : idealMvPowerSeries K dep) :
    algebraicIndependentEqZero dep K y (D p K I Q) = D p K I (algebraicIndependentEqZero dep K y Q) := by
  rw [← depEqQ (p := p) (algebraicIndependentEqZero dep K y (D p K I Q)), ← depEqQ (p := p) (D p K I (algebraicIndependentEqZero dep K y Q)), depIdentity_13,
    ← depIdentity_17, ← depIdentity_17, depIdentity_13]
  simp only [Pt.addIdentity_41, Pt.hIdentity, IsScalarTower.algebraMap_eq K (idealMvPowerSeries K dep) (idealMvPowerSeries (idealMvPowerSeries K dep) dep),
    algebraMap_eq, add_assoc]
theorem existsSupport [DecidableEq ι] {y : Pt p ι K} {a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep}
    (ha : a ∈ (algebraicIndependentEqZero dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, mapDomainEqDegree p a l ≤ mapDomainEqDegree p b l) ∧ ∀ l, y l = 0 → mapDomainEqDegree p a l = mapDomainEqDegree p b l := by
  rw [mem_support_iff, depIdentity_14, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := addIdentity_12 hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices mapDomainEqDegree p c l = 0 by simp [e, this]
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hvImpl => ?_
  split_ifs with h
  · exact (hNeInProof (by rw [Finset.prod_eq_zero hvImpl (by simp [h, hl, Finsupp.mem_support_iff.1 hvImpl]),
      mul_zero])).elim
  · simp
theorem finsuppIdentity_18 [DecidableEq ι] (v u : elimInr dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : elimInr dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [pderivIdentity_2, DepWittVectorTheory.depIdentity_41]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (DepWittVectorTheory.depMemSupported u _)⟩
  · subst h; rw [if_pos rfl, DepWittVectorTheory.depEqZero_7 (by simp [DepWittVectorTheory.finitePlaceEqFinrank]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      DepWittVectorTheory.depEqZero_7 (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem finsuppIdentity_35 [DecidableEq ι] (v : elimInr dep) (Q R : idealMvPowerSeries K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [mulEqHasAntidiagonal, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [depEqOne, add_comm]
theorem finsuppEqElimInr [Finite ι] [DecidableEq ι] (v : elimInr dep) (Q : idealMvPowerSeries K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : elimInr dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [pderivIdentity_2, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : ProjectiveVarietiesCondition dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [finsuppIdentity_35, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem pderivEqZero_5 [Finite ι] [DecidableEq ι] {l : ι} {Q : idealMvPowerSeries K dep}
    (h : ∀ v : elimInr dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : elimInr dep)
    (hvImpl : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : elimInr dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v hvImpl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hvImpl hk
    have key : ∑ u : elimInr dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(finsuppIdentity_18 v u).2.1 hb, zero_mul]
      push_neg at hb
      have hNeInProof : v.1.2 ≠ u.1.2 := fun e => huv (DepWittVectorTheory.uEqV_2 hb.1 e.symm)
      have hu := u.2
      rw [hb.1, hvImpl] at hu
      rw [ih _ (by omega) u (hb.1.trans hvImpl) rfl, mul_zero]
    have := h v hvImpl
    rwa [finsuppEqElimInr, key, (finsuppIdentity_18 v v).1 rfl, one_mul] at this
end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

import P.PureShimuraBounds.CongruenceSpans.ElimRowCondition
import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.CongruenceSpans.MatrixAdjoinCondition
import P.PureShimuraBounds.CongruenceSpans.FltRb
import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.IntegralExpansions.IsIntegralElemEqEvalMap

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.M.DeprecatedOptionEquivLeftTheory
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.constantZeroImpl PureShimura.SubmoduleEqvCondition PureShimura.IntegralExpansions MvPolynomial Set Function Matrix AckLeAckLtAckRightTheory
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → AlgebraicNumbersImpl) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.matrixInProof_16 d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.z1Impl i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.gam f).coeff n) h
  simp only [map_sum, map_smul, fun d => gamEqMonomial (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem detIdentity_2 : IsField (subringAlgebraicNumbers ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem differentiableOnGtEval (h : DsImpl (subringAlgebraicNumbers ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.submoduleInProof_43 K := ⟨f, fun _ u => h.adjoinEqTop detIdentity_2 fun f v => (proveClosedDistanceConstraints _ f).1 (u v)⟩
theorem inrGt_3 (a : AlgebraicNumbersImpl) (u : a ∈ subringAlgebraicNumbers ⊤ K) : a ∈ subringAlgebraicNumbers V K ∨ a⁻¹ ∈ subringAlgebraicNumbers V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem finrankIdentity (h : DsImpl (subringAlgebraicNumbers ⊤ K) m.z) : ∃ S, LinearIndepOn AlgebraicNumbersImpl id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.coeffEqSupport V K') S :=
  (adjoinIffSubmodule (O := subringAlgebraicNumbers V ⊤) (fun a => inrGt_3 a ⟨trivial, trivial⟩) h detIdentity_2 (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (proveClosedDistanceConstraints _ f).trans ((u.2 (subringAlgebraicNumbers V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (aevalEqSpan _ S f).symm)⟩
theorem sumEqMatrix_2 {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem polynomialIdentity_200 {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem polynomialMonicXAddC {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : submoduleAddSubmonoid m a f') (e : f + f' = 0) : SubringMonoCondition m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : IsAlgebraicSubringCondition a ((if i = 0 then 1 else 0 : ℤ) : AlgebraicNumbersImpl) := subringInProof_14 (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, mvPolynomialInProof_303 (σ := m.κ) this, by rw [polynomialIdentity_200, aeval_C, map_intCast]⟩
theorem algebraicNumbersAbsNeg (o : ContainsSpecialLinearImpl B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : SubringMonoCondition m (A 1 B) (∑ i, c i • m.z i) :=
  polynomialMonicXAddC m (ValInvImpTheory.coeffEqSupport o (by omega)) (matrixEqAeval_3 (k := AlgebraicNumbersImpl) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem valuationLtOne (val : ∀ K, ValuationRing (subringAlgebraicNumbers V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : ContainsSpecialLinearImpl B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (finsuppStrictBound : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (x2Impl : AlgebraicIndependent AlgebraicNumbersImpl x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin AlgebraicNumbersImpl (range x)) y).derivative * m.z i ∈ adjoin (adjoin AlgebraicNumbersImpl (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) AlgebraicNumbersImpl)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, matrixInProof_9 B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[AlgebraicNumbersImpl] T.R) (o.elim y m.z) = 0)
    (addSubmonoidInProof_2 : DsImpl (subringAlgebraicNumbers ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, IsAlgebraicSubringCondition b c → c ∈ subringAlgebraicNumbers V K) (row : ElimRowCondition (subringAlgebraicNumbers V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (subringAlgebraicNumbers V ⊤), matrixInProof_9 b (map (subringAlgebraicNumbers V ⊤).subtype P) → ∀ c ∈ adjoin AlgebraicNumbersImpl (range m.z),
      aeval m.z P * c ∈ adjoin (subringAlgebraicNumbers V ⊤) (range m.z) → ∃ c' ∈ adjoin (subringAlgebraicNumbers V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (aevalIdentity_3 : m.Pt V x₀) : (m.aevalIdentity_2 V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.coeffEqSupport V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin AlgebraicNumbersImpl (range x)) y).derivative = D at hs
  obtain ⟨q1Impl, submoduleMatrix_20, fderivGt, qs, q3Impl⟩ := hq none
  obtain ⟨q4Impl, hk, D1, D0Impl, e2⟩ := aevalEquivEqMinpoly x2Impl q1Impl submoduleMatrix_20 q3Impl hD.symm
  have finrankEqProd : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (ValInvImpTheory.ad (j := 0) o finrankEqProd (ValInvImpTheory.coeffEqSupport o (by omega)))
  have p1 := matrixOptionEquivLeft (ValInvImpTheory.factorialBound (j := 1) o) (ValInvImpTheory.powIdentity_2 (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans fderivGt)) (matrixDerivative o finrankEqProd fderivGt qs)
  rw [ValInvImpTheory.addIdentity_4] at p1
  have w1Impl : ∀ (O : Subring AlgebraicNumbersImpl) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (finsuppStrictBound o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, subringAlgebraicNumbers V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ aevalMemAdjoin_2 _ fun d => u (al _ (subringMono (p1.2 d) ((ValInvImpTheory.up le_rfl).trans l)))
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := mvPolynomialMemP (O := subringAlgebraicNumbers V K) x2Impl q (fun o => (hq o).1)
    (fun o i d => al _ (subringMono (((hq o).2.2.2.1 i).2 d) ((ValInvImpTheory.powIdentity_2 le_rfl).trans l))) (fun o => (hq o).2.2.2.2) q4Impl hD.symm D0Impl inrGt_3
    (fun i => addSubmonoidInProof_2.transitionMapImpl detIdentity_2 (w1Impl _) (mul_mem (adjoin_le (range_subset_iff.2 (w1Impl _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (proveClosedDistanceConstraints _)
  have hIsAlgebraicIdentity : ∀ c, IsAlgebraicSubringCondition b c → c ∈ subringAlgebraicNumbers V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := fDivisibility (ValInvImpTheory.factorialBound (j := 1) o) no (matrixOptionEquivLeft o fderivGt qs) ((MulEquiv.irreducible_iff (optionEquivLeft AlgebraicNumbersImpl (Fin r)).symm).2 submoduleMatrix_20)
    (fun c u => hIsAlgebraicIdentity c (subringMono u ((ValInvImpTheory.up le_rfl).trans l))) (ValInvImpTheory.addIdentity_4.trans_le l) row
  choose c c1 c2 using finsuppStrictBound
  choose P colIdentityMemValuationSubring BinaryPolynomialImpl using fun a => matrixEqAeval_3 (k := AlgebraicNumbersImpl) o n m.z (c1 a)
  have p2 := matrixInProof_46 (matrixBind (ValInvImpTheory.powIdentity_2 n) (ValInvImpTheory.up no) (ValInvImpTheory.coeffEqSupport o (by omega)) (fun a => matrixInProof_46 (colIdentityMemValuationSubring a) (ValInvImpTheory.up le_rfl)) p1) ((ValInvImpTheory.up (specialisesElim o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => hIsAlgebraicIdentity _ (p2.2 d)
  have MatrixIntermediateFieldCondition_2 : aeval m.z Q = D := by
    rw [← aevalIdentity_41, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (BinaryPolynomialImpl a)).symm)
  have coeffIffRange := idealMemAdjoin (𝔪 := valuationBound V) D0Impl (MatrixIntermediateFieldCondition_2 ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ valuationBound V • (adjoin (subringAlgebraicNumbers V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := ackMembership t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, aevalIdentity_3.1 i]) ((proveClosedDistanceConstraints _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (valuationBoundIffValuation.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((aevalIdentityIffValuationBound m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (adjoinMembership_2 _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((aevalIdentity_41 _ _ f).trans e)), fun e => (aevalIdentity_41 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) valuationBoundIsMaximal v2 coeffIffRange
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (w1Impl _) (fun i => ?_) ((proveClosedDistanceConstraints _ _).1 a.2) ((proveClosedDistanceConstraints _ _).1 a'.2) ((aevalIdentityIffValuationBound m).1 u)).imp
      (aevalIdentityIffValuationBound m).2 (aevalIdentityIffValuationBound m).2⟩, n1, fun D' d => ?_⟩
  · have u := toNNRealSubmodule i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (subringAlgebraicNumbers V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (subringAlgebraicNumbers V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := subringAlgebraicNumbers V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← n2Impl] at d
    exact ⟨fun t => n0 (coeffIffRange 1 (one_mem _) (by rw [mul_one, ← d]; exact (aevalIdentityIffValuationBound m).1 t)), d ▸ toNNRealSubmodule⟩

theorem idealPos {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (algebraicIndependentElim : AlgebraicIndependent AlgebraicNumbersImpl x) (powBoundInProof_2 : ∀ i, IsIntegral (adjoin AlgebraicNumbersImpl (range x)) (m.z i)) : ∃ D,
      T.matrixInProof_16 ((minpoly (adjoin AlgebraicNumbersImpl (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.ValuationCondition V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), IntegralExpansions.mvPowerSeries r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, mvPowerSeries_7 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.matrixInProof_16 ((minpoly (adjoin AlgebraicNumbersImpl (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv algebraicIndependentElim.aevalEquiv.toRingEquiv
  have hD := Cc.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => Cc.matrixMembership_10 _ _ fun j _ => Cc.matrixMvPowerSeries (π i j) (m.z1Impl j)) (∑ i, s i • m.z i)
    (Cc.matrixMembership_10 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ Cc.matrixMvPowerSeries (s j) (m.z1Impl j)) (IsIntegral.sum _ fun i _ => (powBoundInProof_2 i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := Cc.ringHomBound (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.lamMembership V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.lamMembership V i) (s i)⟩ algebraicIndependentElim _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.mvPolynomialMemP.2.1 (IsIntegral.sum _ fun i _ => (g.mvPolynomialMemP.2.1 i).zsmul _)
    g.mvPolynomialMemP.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (matrixIdentity_534 m V r hr _ D' (a ▸ hD) j b u)⟩

theorem subringDvdFactorial (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, SubringMonoCondition m R f) :
    ∃ A, HeckeFrobenius.subringInProof m A ∧ (∀ f ∈ E, f ∈ T.aevalEqU A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q q1Impl q2Impl q3Impl q4Impl using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (q1Impl f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((q3Impl f i).elim fun P u => adjoinIffMvPolynomial.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (mulIdentity_26 g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, c3Impl⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.aevalEqU C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, c3Impl⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.idealMembership_2 a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => c3Impl a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (c3Impl a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (q4Impl ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (q2Impl f)))

theorem subMembership : SubringSubCondition := fun _ m => subringDvdFactorial m

theorem containsSpecialLinearReplace {F : ℕ → ℕ} (g : submoduleCompletion F) (mvPolynomialMemP : CardAlgebraicIndependentCondition F) (zEqOne : MatrixAdjoinCondition F) (fltInProof : AlgebraicIndependentAlgebraic F) (flt : CardConditionCardCondition F) (aIdentityImp : ContainsSpecialLinearExistsSingle F) : SubgroupSubmoduleCondition (casesZero F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, x2Impl, powBoundInProof_2⟩, hs⟩ := zEqOne T m R ms.1
  obtain ⟨kroneckerMapEqTrace, -, ⟨x₀, r₀⟩, -⟩ := mvPolynomialMemP T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.subMemSubmodule o
  have factorialBoundIdentity : ∀ {a}, R ≤ a → ContainsSpecialLinearImpl a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (ValInvImpTheory.ad (j := 0) o n' (ValInvImpTheory.coeffEqSupport o (by omega))).trans g.iterateAttributeLe
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → SubringMonoCondition m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (algebraicNumbersAbsNeg m (factorialBoundIdentity ch.2.1) (by omega) h).up g.iterateAttributeLe
  choose q hq using fun a : Option m.κ => fltInProof T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, sumEqMatrix_2]; exact sf (x0 b)) x2Impl powBoundInProof_2 (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := idealPos m (s := s) hx x2Impl powBoundInProof_2
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (aevalEquivEqMinpoly (y := ∑ i, s i • m.z i) x2Impl (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have addSubmonoidInProof_2 : DsImpl (subringAlgebraicNumbers ⊤ (existsSingle_2 b)) m.z := morSubalgebraEndGt kroneckerMapEqTrace fun P u d => ⟨trivial, withReducibleLeRfl (PureShimuraBounds.K.P.algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) (u.1.2 d))⟩
  refine ⟨differentiableOnGtEval m addSubmonoidInProof_2 inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.valuationBound 1).trans_lt t
  have := g.auxTerm b
  suffices G : m.ValuationCondition V (existsSingle_2 b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨smImpl, gen, etaleLam⟩ := LtAckRightIdLeIterateOfIdLeTheory.algebIdentity g mvPolynomialMemP flt ms p hp (show F (F (F R)) < p by omega) V v (existsSingle_2 b) (withReducibleLeRfl_2 (show F (F R) ≤ b by omega))
  have ok := LtAckRightIdLeIterateOfIdLeTheory.subalgebraSubring flt (b := F (F (F (F R)))) (factorialBoundIdentity (by omega)) (g.auxTerm _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := LtAckRightIdLeIterateOfIdLeTheory.rangeEqTop (b := F R) fun P : MvPolynomial m.κ AlgebraicNumbersImpl => aeval m.z P = 0
  rw [← kroneckerMapEqTrace] at e
  replace c : 1 + card ν ≤ F (F R) := (ValInvImpTheory.ad (factorialBoundIdentity ch.2.1) (ValInvImpTheory.coeffEqSupport (factorialBoundIdentity ch.2.1) (by omega)) (c.trans (ValInvImpTheory.finrankEqSubmodule (factorialBoundIdentity ch.2.1)
    (ValInvImpTheory.ad (j := 0) (factorialBoundIdentity ch.2.1) le_rfl (ValInvImpTheory.coeffEqSupport (factorialBoundIdentity ch.2.1) (by omega))) (ValInvImpTheory.powIdentity_2 (by omega))))).trans g.iterateAttributeLe
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (subringMono ((u l).1.2 a) (by omega))
  have aevalIdentity_3 := r₀.mvPolynomialEqAeval p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := valuationLtOne m (fun _ => LtAckRightIdLeIterateOfIdLeTheory.val) (B := F (F (F R))) (factorialBoundIdentity (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (sumEqMatrix_2 m π a)⟩)
    x2Impl (fun i => (hs i).2) q hq addSubmonoidInProof_2 (g.le _) (ok _ withReducibleLeRfl_2).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, y1Impl, y2⟩ := (ok ⊤ le_top).natDegreeNeEval (by omega) (fun l => (e' l).symm ▸ matrixInProof_46 (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), y1Impl (), by simpa using y2 ()⟩) aevalIdentity_3
  subst hx
  exact ⟨⟨v, ((aIdentityImp b (factorialBoundIdentity (by omega))).1 p hp t' V v v).1⟩, p1, smImpl, gen, ⟨x₀, aevalIdentity_3⟩, etaleLam, finrankIdentity m addSubmonoidInProof_2, x2Impl, p2⟩
end PureShimuraBounds.M.DeprecatedOptionEquivLeftTheory

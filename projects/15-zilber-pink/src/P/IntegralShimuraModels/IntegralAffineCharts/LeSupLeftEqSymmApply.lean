import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.JacLie
set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.NumberFieldValuationCondition_3
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring DetIdentityAlgAlgebraicNumbersToData
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def mvPolynomialInProof_2 (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def mvPolynomialInProof_23 : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def derivationInProof_127 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem mvPolynomialMembership_43 (h : a ∈ mvPolynomialInProof_2 δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ mvPolynomialInProof_2 δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem tMembership_21 (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem aMemMvPolynomial (l : S ≤ (mvPolynomialInProof_23 δ).toSubring) (i : IsIntegral S a) : a ∈ mvPolynomialInProof_23 δ := by
  replace i : IsIntegral (mvPolynomialInProof_23 δ) a := isIntegralInProof_6 l i
  let d : Derivation (mvPolynomialInProof_23 δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (mvPolynomialInProof_23 δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem mvPolynomialBound_65 [Algebra AlgebraicNumbersImpl F] {O} : coeffEqSupport F O ≤ (mvPolynomialInProof_23 δ).toSubring := powLeAdd_2 fun c _ => aMemMvPolynomial le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (mvPolynomialInProof_23 δ)) (algebraMap AlgebraicNumbersImpl F) (RingHom.ext_rat _ _))
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : FlipCondition D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem isIntegralMapOfCompEqMem (a : 𝓞 K) : W.κ a ∈ W.toSubringIff S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem primrecGtEncode : ∀ a ∈ S ⊔ coeffEqSupport W.F O, W.π α a ∈ W.pS α S ⊔ coeffEqSupport W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ coeffEqSupport W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ coeffEqSupport W.F O) (iffIffEvalBound.2 ⟨a, m, rfl⟩))
    (powLeAdd_2 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ coeffEqSupport W.F O) (topIffAlgebraicNumbers.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.subringInProof (3 * d ^ 2) ⊓ W.toSubringIff (W.S j ⊔ W.pS α (W.S j') ⊔ coeffEqSupport W.F O)
variable (W j j' α) in
def Jm : FlipCondition s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem uIdentity_8 (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.subringInProof M ⊓ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.subringBound_2 m) (le_sup_left.trans sBound_4)) (inf_le_inf_left _ (sBoundIsIntegralLe A.sBoundLeSupRightLe))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.toSubringIff (W.Z O (W.i j)) := evalBoundInProof_2 isIntegralMapOfCompEqMem (fun l => sBound_4 (leSupRightSubsetClosureMem l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.subringBound_2 m (mul_mem (natCast_mem _ N) (A.evalBoundValuationSubringMem (j := j) j))
  obtain ⟨n, k⟩ := subringBound_7 g1 (sup_le (A.setoidBound.2 ⟨⟨fun a => sLeSubring _ (isIntegralMapOfCompEqMem a), fun l => sLeSubring _ (sBound_4 (leSupRightSubsetClosureMem l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans sBound_4).trans (sLeSubring _))) u.2
  exact subringBound (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.setoidBound.1 le_rfl).2.1 (A.setoidBound.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem zMod_16 (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.etaleLam j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem adjoinLeSubmodule (e : W.Et O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  tMembership_21 l e (fun _ k => (sup_le (c := mvPolynomialInProof_2 (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (zMod_16 A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from mvPolynomialBound_65 m).symm ▸ zero_mem _⟩) k).2) m
theorem leSupLeftLeRflMem (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := tMembership_21 le_sup_left
  (inclusionEtale _ (A.detDistinct_2 botLtIdentity (A.valueNeZero_12 j)) (A.subringIdentity_12 le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (zMod_16 A k)) m
variable (h : DenEqvCondition D D d α)
include h
theorem dvdMulRightLeInf : W.SubmoduleIndepCondition ⊤ d := ⟨A.valuationEqMinpoly _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem diagonalLePow : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.subringBound_2 (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans sBound_4),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.subringMembership_16 h (A.subringBound_2 dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans sBound_4)⟩
section
variable (o : W.SubmoduleIndepCondition O d)
include o
theorem pNeNatDegree_2 (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.toSubringIff (W.pS α (W.S j') ⊔ coeffEqSupport W.F O) := by
  rw [← mulEqOne_2 h, ← (A.castGtDistinct _ _ _ _ h (addIff h)).1]
  exact isIntegralSubringMem (W.π α : W.F →+* W.F) (fun x m => sBound_4 (primrecGtEncode x (A.sBoundLeSupRightLe m))) (o.2 _ (addIff h) _ l)
theorem subringMembershipSupLeSupRightMem : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨subringMembership_34 (A.subringMembership_66 h), sBoundIsIntegralLe (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.powIdentity_148 h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (pNeNatDegree_2 A h o _) e) (sBound_4 (le_sup_left (a := W.pS α _) ⟨_, (A.setoidBound.1 le_rfl).2.2, rfl⟩)))⟩
theorem subringBound_21 : ∃ m, Qq W O d α j j' ≤ subringInProof_25 (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F O) := fun l => sBoundIsIntegralLe A.sBoundLeSupRightLe (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := evalBoundInProof_2 isIntegralMapOfCompEqMem w _
  have s1 := (le_sup_left.trans sBound_4).trans (sLeSubring m)
  rw [uIdentity_8 A (dvd_mul_right _ _)]
  exact ⟨⟨A.subringMembership_66 h, m⟩, fun a u => (subringBound_7 m (sup_le (sup_le s1 (A.sBound_8 h (A.valueNeZero_12 j) (fun a => s1 (A.setoidBoundLeRflMem a))
    (s1 (A.setoidBound.1 le_rfl).2.1) (fun l => sLeSubring _ (w l)) (subringMembership_10 _))) ((le_sup_right.trans sBound_4).trans (sLeSubring m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.subringMembership_66 h) n) u.1, k⟩⟩
theorem subringBoundUIdentityMem (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := subringBound_21 A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (uIdentity_8 A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (sBoundIsIntegralLe (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ mvPolynomialInProof_2 (W.d j b) _ := fun _ m => ⟨l m, l (adjoinLeSubmodule A o.1 m)⟩
  exact (subringBound m (A.detDistinct_2 h (A.valueNeZero_12 j)) l' (mvPolynomialMembership_43 (l' m) (subringMembershipSupLeSupRightMem A h o)) (k u)).2
end
theorem topLeMvPolynomial (l : W.S j ≤ (mvPolynomialInProof_23 δ).toSubring) : Qq W ⊤ d α j j' ≤ (mvPolynomialInProof_23 δ).toSubring := by
  obtain ⟨m, k⟩ := subringBound_21 A h (dvdMulRightLeInf A h) (j := j) (j' := j')
  have l' := (uIdentity_8 A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => aMemMvPolynomial (sup_le l (mvPolynomialBound_65 (O := ⊤))) u.2
  exact k.trans (subringBound m (A.detDistinct_2 h (A.valueNeZero_12 j)) l' ((mvPolynomialInProof_23 δ).inv_mem (l' m)))
theorem arithmeticEqMvPolynomial : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * Jm W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • derivationInProof_127 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (IntegralLieConnections.P.morSubalgebraEndGt _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ mvPolynomialInProof_23 δ := fun l => aMemMvPolynomial (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.etaleLam j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) mvPolynomialBound_65)
    (pNeNatDegree_2 A h (dvdMulRightLeInf A h) l)
  have k1Impl : ∀ a, W.κ a ∈ (mvPolynomialInProof_23 δ).toSubring := fun a => mvPolynomialBound_65 (A.toSubringMembership_4 ⊤ a)
  have k2Impl : ∀ l, W.f (W.i j) l ∈ (mvPolynomialInProof_23 δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.valueNeZero_96 h (A.valueNeZero_12 j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ mvPolynomialInProof_23 δ)
  have : δ _ = 0 := A.setoidBound.2 ⟨⟨k1Impl, k2Impl⟩, (mvPolynomialInProof_23 δ).inv_mem (natCast_mem _ N), (mvPolynomialInProof_23 δ).inv_mem (evalBoundInProof_2 k1Impl k2Impl _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.etaleLam j).2.2.2.1, ((A.etaleLam j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : IntegralLieConnections.MvPolynomialTopCondition)
include int
theorem supportedMembership (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, Jm W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.etaleLam j).2.1 (A.etaleLam j').2.1 (A.hk j j' d α h).1
  (arithmeticEqMvPolynomial A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem expCharPrimeMem (o : W.SubmoduleIndepCondition O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  supportedMembership A h int (diagonalLePow A h).1 (diagonalLePow A h).2 (fun _ _ => subringBoundUIdentityMem A h o) fun a b => ⟨subringIffSubMembership.2 fun γ m => by
    have := congrArg (·.map (W.π (isAlgebraicIff γ.1))) (arithmeticEqMvPolynomial A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (isAlgebraicIff γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      subringIffSubMembership.1 (subringBoundUIdentityMem A h o ((diagonalLePow A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (arithmeticEqMvPolynomial A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (iffIffEvalBound.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.matEqA h x).symm ▸ m)))
    exact isIntegralSubringMem (W.π α : W.F →+* W.F) (fun x m => sBound_4 (sup_le_sup_right l _ (primrecGtEncode x m))) (subringBoundUIdentityMem A (addIff h) o
      ((diagonalLePow A (addIff h)).2 (iffIffEvalBound.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.matEqA h _)⟩))).2⟩
omit A h

theorem idealMemAdjoin : IsOfFinAddOrderLinearIndependent := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨dvdMulRightLeInf A h, fun O o => ⟨expCharPrimeMem A h int o, A.detDistinct_2 h (A.valueNeZero_12 j), subringMembershipSupLeSupRightMem A h o,
    (diagonalLePow A h).2, fun a u => (subringBound_21 A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.maxIdentity a
    exact ((uIdentity_8 A m.2).le (adjoinLeSubmodule A (A.valuationEqMinpoly M m) ((uIdentity_8 A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (isAlgebraicIff γ.1) a = a := fun a u => subringIffSubMembership.1 (sup_le (A.subringBound_2 dvd_rfl) (A.subringBound_2 dvd_rfl) u) γ m
  refine supportedMembership A (subMembershipAddIff m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.aIdentity_43 m u)).symm ▸ u))
    (fun _ _ => leSupLeftLeRflMem A) fun a b => ?_
  have := leSupLeftLeRflMem A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [Jm, of_apply, (W.π _).symm_apply_eq.2 (A.aIdentity_43 m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem toRingHomBound (A : W.FinFiniteDimensionalAlgebraicData H N) {σ u Ψ} (f : submoduleMatrix_2 K σ) (t : W.ClosedAppSubAppData σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have k1Impl : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.zilberPinkHeightsIdentity a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.setoidBound.2 ⟨⟨k1Impl, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (evalBoundInProof_2 k1Impl q _)⟩
theorem arithmeticActionEqSum_2 (A : W.FinFiniteDimensionalAlgebraicData H N) {σ u Ψ y y' z} (t : W.ClosedAppSubAppData σ u Ψ) (m : C.SrcTgtCoreConditionToRData σ y y' u) (e : W.subringInProof_10 y a z) : W.subringInProof_10 y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.maxIdentity a; (t.lv M k a).2 v y y' u z m expSym_3 e
theorem actLe (A : W.FinFiniteDimensionalAlgebraicData H N) {σ u y y'} (f : submoduleMatrix_2 K σ) (m : C.SrcTgtCoreConditionToRData σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (arithmeticActionEqSum_2 (a := a) A t m (polynomialIdentityEqResidue_2 (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).zModIff
  rwa [show Ψ a = a from toRingHomBound A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem gIdentity_17 (A : W.FinFiniteDimensionalAlgebraicData H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : FlipCondition s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (polynomialEqEval m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem commuteIff (int : IntegralLieConnections.MvPolynomialTopCondition) (matrixEqExp : PtsCardCarrierCondition) : SubmoduleMatrixSubringCondition := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' prodEqZero => by
  obtain ⟨β', h', k, -⟩ := (matrixEqExp D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((matrixEqExp D C σ d α y y' u h m).2.1 _ _ _ _ m' prodEqZero).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' prodEqZero
  have s1 : ∀ a ∈ W.S j, Ψ a = a := toRingHomBound A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := toRingHomBound A f t (e := W.π α) (e' := W.π β') A.algEquivCommutesEq A.algEquivCommutesEq fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.oneMulSubringEq h, A.oneMulSubringEq h', ← div_div_div_cancel_right₀ (A.valueNeZero_12 j), map_div₀, z, z, div_div_div_cancel_right₀ (A.valueNeZero_12 j)]
  have s3Impl : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (topLeMvPolynomial A h (δ := W.d j b - derivationInProof_127 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (zMod_16 A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have e3Impl : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (s3Impl i _ ((diagonalLePow A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have e4 : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => s3Impl i _ (expCharPrimeMem A h int (dvdMulRightLeInf A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.etaleLam j).2.1 (A.etaleLam j').2.1 r' (arithmeticEqMvPolynomial A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have prodEqMul : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := IntegralLieConnections.P.continuousIdentity_2 r.lie.2 ψ
      simp only [m1, prodEqMul] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.linearMapIff
      simp only [IntegralLieConnections.RangeIsAlgClosedCondition.ad, IntegralLieConnections.P.mapMatrixIdentity, IntegralLieConnections.P.continuousIdentity, prodEqMul, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, IntegralLieConnections.RangeIsAlgClosedCondition.isIntegralToSubring, map_sum] at this
      simp only [RingHom.mapMatrix_apply, e4, m1, Matrix.map_smul' _ _ _ ψ.map_mul, prodEqMul, e3Impl] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, prodEqMul] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => e3Impl i _))
  have c1 : ∀ a b z, W.subringInProof_10 y (W.c j j' α a b) z → W.subringInProof_10 y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ arithmeticActionEqSum_2 A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ arithmeticActionEqSum_2 A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (actLe A f m l) (actLe A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← gIdentity_17 A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).toPIdentity (c1 a b _ (p a b))]
end PureShimura.IntegralAffineCharts.NumberFieldValuationCondition_3

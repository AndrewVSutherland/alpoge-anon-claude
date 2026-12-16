import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EtCompAssoc

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}
variable {φ : A →+* A} {u : FlipCondition n A}

open Classical in
def existsMvPolynomialAeval (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) (g : FlipCondition n A) : FlipCondition n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem iffElimCondition : existsMvPolynomialAeval H Λ g = 0 ↔ g ∈ submoduleInProof_7 H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem matrixApplyIteEq (f : A →+* B) : existsMvPolynomialAeval H Λ (g.map f) = (existsMvPolynomialAeval H Λ g).map f := Matrix.ext fun _ _ => by simp [existsMvPolynomialAeval, apply_ite f]
theorem singleIdentity_18 (f : A →+* B) (i : Fin n) : (Pi.single i 1 : MatrixMvPolynomialCondition n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def submoduleSubfield_2 (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) (A : Type) [CommRing A] (g : FlipCondition n A) : Option (Option (Fin n)) → FlipCondition n A
  | none => existsMvPolynomialAeval H Λ g
  | some none => gᵀ * isKillingDistinct H.L A * g - isKillingDistinct H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem submoduleSubfieldIdentity_8 (f : A →+* B) (s) : submoduleSubfield_2 H Λ B (g.map f) s = (submoduleSubfield_2 H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact matrixApplyIteEq f
  · rw [submoduleSubfield_2, submoduleSubfield_2, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, mapMatrixIdentity_6, transpose_map]
  · rw [submoduleSubfield_2, submoduleSubfield_2, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, singleIdentity_18 f, ringHomMapMulVecEq, algebraMapIdentity_2, algebraMapIdentity_2]
theorem submoduleSubfieldIff_2 (γ : StdIsUnitSepData H A) : (∀ s, submoduleSubfield_2 H Λ A g s = 0) ↔ DerivationSubmoduleDiagonalCondition H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, ChevalleyGroups.aevalInProof_4 fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    submoduleIff_23.1 (iffElimCondition.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.isKillingDistinct
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [iffElimCondition.2 (submoduleIff_23.2 a.2), sub_eq_zero.2 (L.MvPolynomialIsHomogeneousCondition.isKillingDistinct a.1.2 (mul_nonsing_inv _ (analyticAtGtDet a))), sub_eq_zero.2 (a.1.2 _)]
def eD (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) (A : Type) [CommRing A] (g : FlipCondition n A) : Option (Fin n) → FlipCondition n A
  | none => existsMvPolynomialAeval H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem matrixMapSubEq_2 (f : A →+* B) (s) : eD H Λ B (g.map f) s = (eD H Λ A g s).map f := by
  rcases s with _ | i
  · exact matrixApplyIteEq f
  · rw [eD, eD, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, singleIdentity_18 f, ringHomMapMulVecEq,
      algebraMapIdentity_2, algebraMapIdentity_2]
theorem addIdentity_920 (s) : eD H Λ A (g + g') s = eD H Λ A g s + eD H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [eD, existsMvPolynomialAeval, ite_add_ite]
  · simp only [eD, add_mulVec, L.addIdentity_2]; noncomm_ring
theorem matrixSmulMulVecEq_2 (π : A) (s) : eD H Λ A (π • g) s = π • eD H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [eD, existsMvPolynomialAeval]
  · simp only [eD, smul_mulVec, L.matrixMapSmulEq, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem subalgebraIff_11 (γ : StdIsUnitSepData H A) : (∀ s, eD H Λ A g s = 0) ↔ ∃ y ∈ ChevalleyGroups.submoduleInProof_108 H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.toTwoFamGenSymData.valuationBound_6 fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.toTwoFamGenSymData.valueEqZero_7 (iffElimCondition.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [iffElimCondition.2 (ChevalleyGroups.submoduleMembership_7 a), sub_eq_zero.2 (L.mulIdentity_3 _ _)]
theorem degreeOfLeN {π : A} (z : π * π = 0) : DerivationSubmoduleDiagonalCondition H Λ (1 + π • g) ↔ ∀ s, eD H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      eD H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.matrixMapSmulEq, smul_mul_smul_comm, z, zero_smul]
    rw [eD, add_mulVec, one_mulVec, L.addIdentity_2, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : FlipCondition n A) ∈ submoduleInProof_7 H A Λ := submoduleIff_23.2 isUnitOneDiagonal.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    ChevalleyGroups.aevalInProof_4 fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, submoduleIff_23.1 (add_mem o (iffElimCondition.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [iffElimCondition.2 ((Submodule.add_mem_iff_right _ o).1 (submoduleIff_23.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem subInProof_120 : subIsSymm p 0 0 g = g := by simp [subIsSymm]
theorem mulOneSubring : subIsSymm p k 1 g = 1 + (p : A) ^ k • g := by simp [subIsSymm]
theorem spanIff_5 (P : IsRegularIsAdicCompleteCondition p A) : DerivationSubmoduleDiagonalCondition H Λ ((subIsSymm p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, eD H Λ _ (g.map (mk (idealValuationSubring p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [matrixOneApplyEq_2, mulOneSubring, degreeOfLeN (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [matrixSmulMulVecEq_2, matrixMapSubEq_2, matrixMapSubEq_2, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((spanIff_3 P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem pMembership (ex : SubmonoidSubmoduleCondition) (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (γ : StdIsUnitSepData H A) (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ) (a : DerivationSubmoduleDiagonalCondition H Λ u) (o : affineHeightIdeal p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : FlipCondition n B), addSubgroupInProof p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := adjugateIdentity_2.1 o
  rw [← mulOneSubring] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, eD H Λ T (w.map y) s = 0 := fun y z s =>
    (matrixMapSubEq_2 (g := w.map (mk (idealValuationSubring p A))) (Ideal.Quotient.lift _ y (primrecGtEncode z y)) s).trans (by
      rw [(spanIff_5 P).1 (aevalIdentity_7 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (eD H Λ) (fun _ _ _ _ f _ => matrixMapSubEq_2 f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => adjugateIdentity_2.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => spanIff_5) (fun T _ => by simpa using spanIffG_3)
    fun F _ _ f z => ?_
  · rw [oneIdentity_15, mul_one, addIdentity_920, h, x y z, add_zero]
  · rw [matrixOneApplyEq_2]; simp only [mulOneSubring, oneIdentity_15, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (subalgebraIff_11 (γ.map f)).1 (x f z)
  choose t ht using fun i => xMemE hp (y i)
  refine ⟨_, (subalgebraIff_11 (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [mulOneSubring, z] using one_mem _⟩
  rw [oneIdentity_15, mul_one, e]
  exact (congrArg (· + _) (algebraMapIdentity_2 (canonicalHeights_5 hp z) t).symm).trans ((L.addIdentity_2 _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def KInProof (H : SingleSubmoduleSpanCoprimeData n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem derivationEqSubgroup (h : ChevalleyGroups.SubfieldCountableCondition) (h' : ChevalleyGroups.ForAllDataIsLocalRingCondition_2) (σ : ChevalleyGroups.Std H) : ∃ c, 0 < c ∧ polynomialInProof_3 H c ∧ KInProof H c := by
  obtain ⟨c, c0, κ⟩ := mulIdentity_5 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := isAdicCompleteIsLocalRing F; have := isAlgClosedIsLocalRing_3 F
  obtain ⟨h, b, e⟩ := a Λ F (canonicalHeights_5 hp z) p 1 hp.two_le (subalgebraSubring (isUnitFactorial (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (isUnitOneDiagonal (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem existsAddSubgroupSubalgebra (ex : SubmonoidSubmoduleCondition) (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (hc : c < p) (κ : polynomialInProof_3 H c) (natDegreeEqQ : KInProof H c) (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ)
    (a : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u) (o : SubalgebraSubringCondition H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : FlipCondition n B), addSubgroupInProof p H (ChevalleyGroups.evalGt ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial P)
  have γ := (κ.existsIsUnitFactorial A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (submoduleSubfield_2 H (ChevalleyGroups.evalGt ⊤ μ)) (fun _ _ _ _ f _ => submoduleSubfieldIdentity_8 f) (w := 0) (mul_nonsing_inv _ (analyticAtGtDet a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => idealMemSpanSingleton) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (submoduleSubfieldIff_2 (γ.map y)).2 (addMemIsUnitNonsingInvIff ((submoduleSubfieldIff_2 (γ.map y)).1 h) (aevalIdentity_7 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, subInProof_120, subInProof_120]; exact spanIffG_3
    · rw [subInProof_120, zero_add, pow_one, submoduleSubfieldIff_2 (γ.map (mk _))]
    have δ := κ.existsIsUnitFactorial F (isUnitFactorial_3 v f)
    obtain ⟨h, b, e⟩ := natDegreeEqQ _ p F hp z (isUnitFactorial_3 v f) _ (emptyMembership δ.1.toTwoFamGenSymData (subMembership δ.1 δ.2 (o.2 F f) (aevalIdentity_7 a f)))
    exact ⟨h, (submoduleSubfieldIff_2 δ.1).2 (lieSubmoduleIff δ.1.toTwoFamGenSymData b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet (aevalIdentity_7 a f))],
      by rw [subInProof_120]; exact ChevalleyGroups.biSupMonoComapLe le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (analyticAtGtDet b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := pMembership ex el hp (γ.map i) b.pad b.natDegreeEqQ (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (aevalIdentity_7 b.aut ψ) (aevalIdentity_7 a i)) (isAlgebraicValuation b.aut))
      (mulNonsingInvCancelRightMatrix (analyticAtGtDet b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem uniformPoints_40 (h : ChevalleyGroups.SubfieldCountableCondition) (h' : ChevalleyGroups.ForAllDataIsLocalRingCondition_2) (ex : SubmonoidSubmoduleCondition) (el : IdealIsAdicCompleteCondition) : GeneralPositionLangCondition := fun _ _ _ σ => let ⟨c, c0, κ, natDegreeEqQ⟩ := derivationEqSubgroup h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, ringHomInProof, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, isUnitOneDiagonal, idealMemSpanSingleton,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, idealMemSpanSingleton⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := existsAddSubgroupSubalgebra ex el hp hc κ natDegreeEqQ P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.etaleLam, b.fin, fun Q q m => ?_, b.natDegreeEqQ, b.mvPolynomialNeAeval, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a idealMemSpanSingleton⟩
    obtain ⟨F, _, _, f, rfl⟩ := polynomialEqEval Q q
    obtain ⟨f, rfl, -⟩ := b.surjectiveMulVec F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory

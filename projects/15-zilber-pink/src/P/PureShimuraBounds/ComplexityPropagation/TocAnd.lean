import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.ZModIdentity
import P.PureShimuraBounds.ComplexityPropagation.SecondCountableTopologyRangeMulVecLin

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.MapBindKerTheory
open PureShimura PureShimura.L PureShimura.matrixInProof_3.TopAdjoinIUnionTheory Matrix Submodule Set PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.LT.A (idealEqFinrank)
open PureShimuraBounds.K.ForAllDataInProof (denIsIntegral detIdentity_2 intermediateFieldSubalgebraGt_2 intermediateFieldInProof_11)
open PureShimuraBounds.K (sAImpl mulIdentity CsImpl mvPolynomialValuationSubring subgroupEquivEval powBoundInProof_5)
variable {F G : Sc} {R n m : ℕ} {U V : CoeffConstantZeroCondition n}

theorem submoduleInProof_572 {x : MatrixMvPolynomialCondition n ℚ} (h : submoduleInProof_32 R x) : submoduleInProof_32 R (idealEqFinrank x) := fun i => algebraMapIff_2 (Rat.castHom ℂ) (h i)
theorem cardEqAlgebraMap {q : ℚ} (h : IsAlgebraicSubringCondition R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  factorialIdentity_2 ((denIsIntegral R q (algebraMapIff_2 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : SubringCoeffCondition R U) : integralBound U ≤ span ℂ {x ∈ integralBound U | submoduleInProof_32 R x} :=
  (integralBoundLeSpan h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨integralBoundIff.2 p.1, submoduleInProof_572 p.2⟩))
theorem subgroupZModFactorial (h : SubringCoeffCondition R U) : AdelicGaloisAction.SubmoduleSpanCondition U (R.factorial * R) := subgroupZMod_77 h R.factorial_pos fun _ p i => cardEqAlgebraMap (p i)
section
variable (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R)
include g b
theorem pairEqBase : R.factorial ≤ F R := (subgroupEquivEval (sAImpl b) _ 9).trans (g.le R)
theorem pairEqInt : R.factorial * R ≤ F R := (subgroupEquivEval (sAImpl b) _ 9).trans (g.le R)
theorem f3Impl : R * (R.factorial * R) ≤ F R := (subgroupEquivEval (sAImpl b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem cardFinTransLe_4 {T : Set (MatrixMvPolynomialCondition n ℂ)} (t : ∀ l ∈ T, submoduleInProof_32 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ idealEqFinrank x = 0) : SubringCoeffCondition (F R) U := by
  refine (evalEqZero_14 fun x p i => (intermediateFieldSubalgebraGt_2 (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => submoduleIff_15.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => subringMono ?_ (monotoneSubmoduleCompletion g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact subringInProof_14 (by exact_mod_cast v) ((b2Impl b).trans (rBound_3 1 R))
theorem existsMatrix_19 {T : Set (MatrixMvPolynomialCondition n ℚ)} (t : ∀ l ∈ T, submoduleInProof_32 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : SubringCoeffCondition (F R) U :=
  cardFinTransLe_4 g b l (T := idealEqFinrank '' T) (forall_mem_image.2 fun l p => submoduleInProof_572 (t l p)) fun x => by
    simp only [h, forall_mem_image, castHomMapDotProductEq, Rat.cast_eq_zero]
theorem aevalEqRange (h : integralBound U ≤ span ℂ {x ∈ integralBound U | submoduleInProof_32 R x}) : ∃ T : Set (MatrixMvPolynomialCondition n ℂ), (∀ l ∈ T, submoduleInProof_32 (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ idealEqFinrank x = 0 := by
  have := ((natDegreeNeEval g.le R (Fin n) {x ∈ integralBound U | submoduleInProof_32 R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => subringCard (b2Impl b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, natDegreeEqPolynomial (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem tocInProof (h : integralBound U ≤ span ℂ {x ∈ integralBound U | submoduleInProof_32 R x}) : SubringCoeffCondition (F (F R)) U :=
  let ⟨_, t, k⟩ := aevalEqRange g b l h; cardFinTransLe_4 g (factorialBoundIdentity g b) (l.trans (le1Impl g R)) t k
theorem degreeOfLeN (h : SubringCoeffCondition R U) (h' : SubringCoeffCondition R V) : SubringCoeffCondition (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := aevalEqRange g b l (toc h); let ⟨T', t', k'⟩ := aevalEqRange g b l (toc h')
  cardFinTransLe_4 g (factorialBoundIdentity g b) (l.trans (le1Impl g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, subringInProof_5 R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mulIdentityCardGtGt {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : subringInProof_5 (F^[5] R) a := by
  have := PureShimuraBounds.K.SubringEqvCondition.sAImpl intermediateFieldInProof_11 b
  have : mulIdentity (sAImpl b) n 0 := ⟨l⟩
  have : CsImpl ℂ (sAImpl b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : ElimCardValuationSubringCondition (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := mvPolynomialValuationSubring (sAImpl b) 40
  exact fun i j => subringMono (submoduleMatrix_5.logLeFinrank (b.trans (rBound_3 40 R)) (subgroupEquivEval (sAImpl b) _ 40) d h p (i, j, ())) ((addIdentity_4 3 40 R).le.trans (powBoundInProof_5 g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem evalLeMul_2 (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, submoduleInProof_32 R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : submoduleInProof_32 (F^[5] R) x := by
  have := PureShimuraBounds.K.SubringEqvCondition.sAImpl intermediateFieldInProof_11 b
  have : mulIdentity (sAImpl b) n 0 := ⟨l⟩
  have : mulIdentity (sAImpl b) m 0 := ⟨l'⟩
  have : CsImpl ℂ (sAImpl b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : CsImpl ℂ (sAImpl b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : ElimCardValuationSubringCondition (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := mvPolynomialValuationSubring (sAImpl b) 40
  exact fun i => subringMono (submoduleMatrix_5.logLeFinrank (b.trans (rBound_3 40 R)) (subgroupEquivEval (sAImpl b) _ 40) d h p (i, ())) ((addIdentity_4 3 40 R).le.trans (powBoundInProof_5 g (by omega) R))
end
section
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} (g : submoduleCompletion F) (s : submoduleInProof_25 R D.L)
include s
theorem castInProof_11 {K : Type} [CommRing K] (i) : subringInProof_5 R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => subringInProof_14 (s.2.2 i j k) (b2Impl s.1)
include g
theorem subringInProof_94 {K : Type} [CommRing K] : subringInProof_5 (F (F R)) (isKillingDistinct D.L K) := fun i j => algebraMapIff_2 (Int.castRingHom K)
  (sumMembership_12 g (factorialBoundIdentity g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (le1Impl g R)) fun k _ =>
    mulMemNonunits g s.1 ((Fintype.card_fin _).trans_le s.2.1) (castInProof_11 (K := ℤ) s i) (castInProof_11 s j) k k)
theorem idealIdentity_3 (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : SubringCoeffCondition (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := colLeSpan h
  have := mulIdentityCardGtGt g s.1 s.2.1 (castInProof_11 s) (ballIdentity D) p
  exact tocInProof g (containsSpecialLinear_2 g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem subDep_11 {y} (h : D.FiniteDimensionalStarCondition y) (k : submoduleInProof_32 R y) : SubringCoeffCondition (F (F R)) (D.subDep y) := by
  obtain ⟨W, p, q⟩ := comapIdentityIff_2 h
  have w : SubringCoeffCondition (F R) W := cardFinTransLe_4 g s.1 s.2.1 (T := {comapIdentity y}) (forall_eq.2 fun i => algebraMapIff_2 Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact existsMatrix_19 g (factorialBoundIdentity g s.1) (s.2.1.trans (le1Impl g R)) (T := {x ∈ W | submoduleInProof_32 (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => supportIdentity a (w c)⟩
variable (h : SubringCoeffCondition R U)
include h
theorem submoduleInProof_601 (c : U ≤ D.cenImpl U) {x} (p : x ∈ integralBound U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : submoduleInProof_32 (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := sumIff_4 (toc h)
  exact evalLeMul_2 g s.1 s.2.1 (castInProof_11 s) (l.trans s.2.1) k ((countableSubmodule c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem cenInProof_3 : SubringCoeffCondition (F (F R)) (D.cenImpl U) :=
  existsMatrix_19 g (factorialBoundIdentity g s.1) (s.2.1.trans (le1Impl g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact subringInProof_73 g s p.2 i) (cenIff_4 (fun _ => And.left) h)
theorem subsetSpanSubmodule : SubringCoeffCondition (F (F R)) (D.aevalEqPolynomial U) := evalLeAevalIdentity h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, submoduleInProof_215 g s p.2 q.2⟩
theorem factorialInProof_179 {N} (d : D.MatrixSubmoduleCondition U N) : D.MatrixSubmoduleCondition U (F^[4] R).factorial := (denIffCastRingHom (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := aevalEqRange g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (denIffCastRingHom d.1).1 d i
  have e := linearIndependentEqInl k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | submoduleInProof_32 R x}, submoduleInProof_32 (F^[3] R) (idealEqFinrank (isKillingDistinct D.L ℚ *ᵥ x)) := fun x =>
    submoduleInProof_572 (submoduleInProof_157 g (containsSpecialLinear_2 g s.1 2) (c.trans (up g R 0 2)) (subringInProof_94 g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (natDegreeNeEval g.le (F^[3] R) _ _ _ _ ⊤ (containsSpecialLinear_2 g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [subringCard (b2Impl (containsSpecialLinear_2 g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (cardEqAlgebraMap (o j)).imp fun _ => And.left⟩
end
variable (h : WithTopCondition F G)
include h
theorem ssImpl : SSImpl G := fun D R U V s => have g := h.1
  ⟨fun a => (tocInProof g s.1 s.2.1 a).mono (h.valuationBound_10 R 2), fun a => (idealIdentity_3 g s a).mono (h.valuationBound_10 R 7), fun _ a b => (subDep_11 g s a b).mono (h.valuationBound_10 R 2), fun a =>
    ⟨fun b => (degreeOfLeN g s.1 s.2.1 a b).mono (h.valuationBound_10 R 2), (cenInProof_3 g s a).mono (h.valuationBound_10 R 2), (subsetSpanSubmodule g s a).mono (h.valuationBound_10 R 2),
      fun _ d => ⟨_, (pairEqBase g (containsSpecialLinear_2 g s.1 4)).trans (h.valuationBound_10 R 5), factorialInProof_179 g s a d⟩, fun _ p c i => subringMono (memLiftsLiftsIffCoeffLifts Complex.ofRealHom Complex.ofReal_injective
        (submoduleInProof_601 g s a c (PureShimura.LT.A.comapIdentityIffSubmodule.2 p.2.2) (expIdentity p.1) i)) (h.valuationBound_10 R 5), let ⟨m, φ, r, b, e⟩ := inrBound (subgroupZModFactorial a)
      ⟨m, φ, r, fun i j => subringInProof_14 (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (f3Impl g s.1)).trans (h.valuationBound_10 R 1))))
        ((b2Impl s.1).trans (h.valuationBound_10 R 0)), e⟩⟩⟩
theorem monoValuationBound : SubmoduleCenCondition_3 G := fun _ R _ s a c _ p q => (submoduleInProof_601 h.1 s a c p q).mono (h.valuationBound_10 R 5)
theorem aevalEqSpan : SubmonoidCondition G := fun R _ _ b _ => ⟨fun a => (subgroupZModFactorial a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((pairEqInt h.1 b).trans (h.valuationBound_10 R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => subringInProof_14 (k i) (b2Impl b)⟩))⟩
theorem linearIndependentMemSubmodule : NumberFieldMulVecCondition G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := detIdentity_2 R {z | IsAlgebraicSubringCondition R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := evalEqZero_3 f s
  have : mulIdentity (sAImpl b) {z : ℂ | IsAlgebraicSubringCondition R z}.ncard 1 := ⟨k⟩
  have : mulIdentity (sAImpl b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((subgroupEquivEval (sAImpl b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := linearIndependentEqSpan (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (natDegreeNeEval g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (factorialBoundIdentity g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => subringMono (s _ (p k) i) (le1Impl g R)) ((s x o).mono (le1Impl g R))).2 z ((valuationStrictBound u z).trans r)
    exact ⟨w, (valuationStrictBound u w).symm.trans r', fun k => (cardEqAlgebraMap (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := existsBasis j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (pairEqBase g (containsSpecialLinear_2 g b 2))
  refine ⟨m, l.trans (h.valuationBound_10 R 1), β, fun j => ?_⟩
  have b3Impl := containsSpecialLinear_2 g b 3
  have v := fun k => subringMonoSubringCard g b3Impl (subringInProof_14 (K := ℚ) ((a j k).trans d) (b2Impl b3Impl))
    (subringFderivIdentity (subringInProof_14 (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (b2Impl b3Impl)))
  simp only [Int.cast_natCast] at v
  have z := submoduleInProof_157 g (factorialBoundIdentity g b3Impl) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => subringMono (s _ (p k) i) (up g R 0 4)) (submoduleInProof_572 v)
  rw [w, ← valuationStrictBound]
  exact z.mono (h.valuationBound_10 R 5)

end PureShimuraBounds.ComplexityBounds.MapBindKerTheory

import P.PureShimuraBounds.CanonicalModels.ColIdentityDetMatrix
import P.PureShimuraBounds.CanonicalModels.AEigenspace

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory Matrix MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem impSubringMono (h : expAevalIdentity R a) (l : R ≤ R') : expAevalIdentity R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => subringMono (u.2 i) l⟩⟩
theorem divNeZeroMapNeZero (h : expAevalIdentity R a) (p : IdealIndRenameBindData a a') : expAevalIdentity R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨existsIsUnitFactorial_2 p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem mulNeZeroSmulApply_2 (h : IdealIndRenameBindData a a') (k : IdealIndRenameBindData b b') (l : IdealIndRenameBindData c c') : IdealIndRenameBindData (mvPolynomialPolynomial_3 a b c) (mvPolynomialPolynomial_3 a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [mvPolynomialPolynomial_3, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem mulNeZeroUniv (g : ContainsSpecialLinearImpl R) (n : mvPolynomialPolynomial_3 a b c ≠ 0) (h : expAevalIdentity R a) (k : expAevalIdentity R b) (l : expAevalIdentity R c) : expAevalIdentity (A 1 R) (mvPolynomialPolynomial_3 a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := prodIffFilter (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine subringMono ((congrArg _ ?_).mp this) (powBoundUnfold g)
  simp only [mvPolynomialPolynomial_3, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem mulZeroNeIff {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : IdealIndRenameBindData (s y) a) : AevalMatrixCondition X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [mvPolynomialIdentity_11 h, v y hy, mul_zero]
theorem qEqP (n : a ≠ 0) : ∃ i p, IdealIndRenameBindData a p ∧ p i = 1 ∧ ∀ q, IdealIndRenameBindData a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem mulIdentityCardGt_3 (iso : ContainsSpecialLinearCardCondition_2) {T : (κ × κ' × κ' → ℂ) → Prop} (d : ElimCardValuationSubringCondition R T) (a0 : a ≠ 0) (b0Impl : b ≠ 0) (h : ∀ p₁ p, IdealIndRenameBindData a p₁ → IdealIndRenameBindData b p →
    T (mvPolynomialPolynomial_3 p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (mvPolynomialPolynomial_3 q.1 q.2 q.2) → IdealIndRenameBindData a q.1 ∧ IdealIndRenameBindData b q.2) : expAevalIdentity (A 16 R) b := by
  obtain ⟨⟨i, p₁, q1Impl, e1, u1⟩, j, p, q, e, u⟩ := And.intro (qEqP a0) (qEqP b0Impl)
  have : mulIdentity (cardGt g) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (logDet.subringLinearMap (s := cardGt g) d).comp
  have k : ElimCardValuationSubringCondition (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := addSubmonoidImp g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.rBound_3 1 R)) (containsSpecialLinearIntermediate g _) k ⟨e1, e, (h _ _ q1Impl q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ q1Impl q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact divNeZeroMapNeZero ⟨existsIsUnitFactorial_2 q b0Impl, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (psImpl q)
theorem lNeMul {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, expAevalIdentity R (z y) ∧ expAevalIdentity R (z' y)) {L : Matrix κ κ' ℂ} (hLNonneg : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ MvPolynomialMatrixCondition ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 mulBoundInProof using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : mulIdentity (cardGt g) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, CsImpl ℂ (cardGt g) (x y) 0 := fun y => ⟨fun i => hx y ▸ mulBoundInProof y i.1⟩
  have : ∀ y, CsImpl ℂ (cardGt g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : ElimCardValuationSubringCondition (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := addSubmonoidImp g
  have c1 : contDiffAtEqFderiv ℂ Unit ≤ A 1 R := containsSpecialLinearIntermediate g _
  have c2 : contDiffAtEqFderiv ℂ (Matrix κ κ' ℂ) ≤ A 1 R := containsSpecialLinearIntermediate g _
  have b1Impl : ContainsSpecialLinearImpl (A 1 R) := g.trans (P.rBound_3 1 R)
  have l := P.rBound_3 2 (A 1 R)
  obtain ⟨L', ⟨l1, l2Impl⟩, expLeNorm⟩ := (ForAllDataInProof.intermediateFieldInProof_10 _ _ _ b1Impl c1 c2 _ k () () L ⟨hLNonneg, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, ForAllDataInProof.algebraicIndependentAlgebraic_2.1 _ _ _ (b1Impl.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) expLeNorm, fun y hy i j => ?_⟩
  have := l2Impl ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem mulIdentityCardGt_2 {L : Matrix κ κ' ℂ} (l : MvPolynomialMatrixCondition ℂ R L) (h : expAevalIdentity R b) (z : L *ᵥ b ≠ 0) : expAevalIdentity (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : mulIdentity (cardGt g) (Fintype.card κ') 0 := ⟨n'⟩
  have : CsImpl ℂ (cardGt g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : CsImpl ℂ (cardGt g) L 0 := ⟨l⟩
  have k : MvPolynomialMatrixCondition ℂ ((cardGt g).mvPolynomialInProof_3 9) (L *ᵥ x) := integralBound _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => subringMono (k (i, ())) (cardGtMvPolynomial g 9)⟩

end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear

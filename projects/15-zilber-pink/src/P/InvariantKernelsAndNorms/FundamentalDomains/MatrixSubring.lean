import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.PureShimuraBounds.PolydiscPointCounting.ExistsPrime
import P.InvariantKernelsAndNorms.FundamentalDomains.ToAffineIdentity2
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition PureShimuraBounds PureShimuraBounds.SizeBounds
variable [Sc] {D : Dt}
omit [Sc] in
theorem addBound_15 {R : ℕ} (s : (subringInProof_5 D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem matrixGtPrime (h : MatrixLieCondition_3 D) :
    SizeBounds.matrixInProof_7 (subringInProof_5 D.L) 76 subringInProof_5 fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, SpanBoundArithmeticActionCondition D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => PureShimuraBounds.W.existsPrime (D := D) (R := R) K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.intermediateFieldInProof_10 K.ForAllDataInProof.algebraicIndependentAlgebraic_2 K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.denIsIntegral
  refine matrixInProof_7.langSilvermanConjectureArithmetic (j := 74) ?_ fun R b s => p R b s.1 (addBound_15 s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold PureShimuraBounds.ContainsSpecialLinearImpl; omega) (by omega)
    (addBound_15 ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem factorialBound_44 {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : PureShimuraBounds.W.wbImpl n R + n * n + n.factorial * r ^ n ≤ ValuationSubringValuationCondition 99 R := by
  have x : ∀ {m}, m ≤ R → Bd (subringInProof_5 R) (subringInProof_5 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @Bd.add (subringInProof_5 R) i j a b _ x y
  have m := fun {a b i j} x y => @Bd.mul (subringInProof_5 R) i j a b _ x y
  have w := fun {a b i j} x y => @Bd.pow (subringInProof_5 R) i j a b _ x y
  have s := fun {a i} x => @Bd.succImpl (subringInProof_5 R) i a _ x
  have f := fun {a i} x => @Bd.cardEqAlgebraMap (subringInProof_5 R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (monotoneInProof_5 (by decide) le_rfl)
theorem matrixSubring_26 {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : SpanBoundArithmeticActionCondition D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    SizeBounds.matrixInProof_7 ((subringInProof_5 D.L).depGt (subringInProof_5 r)) 99 subringInProof_5 fun c : ℕ => ∀ D' ι (X : ℕ), W.PrimeMatrixCondition D D' ι X X → ∃ (Z : _) (ν : FlipCondition D'.n ℚ_[r] → ℝ → Prop),
    SpanBoundArithmeticActionCondition D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (totalDegreeGt D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .subringLinearMap (toAffineIdentity h₀) fun R s => (PureShimuraBounds.W.toAffineIdentity h₀ (addBound_15 s.1) hz).imp fun c h => ⟨h.1.trans (factorialBound_44 s.1.1 s.2), h.2⟩
end PureShimura.InvariantKernel.M

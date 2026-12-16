import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.Small
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex

set_option autoImplicit false
namespace MixedShimuraBounds.H.MapBindKerTheory
open MvPolynomial PureShimuraBounds PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimuraBounds.K (sAImpl subgroupEquivEval)

theorem isHomogeneousDvdCastRingHom {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | matrixInProof_9 R f}) :
    ElimCardValuationSubringCondition R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → LstSubgroupCondition.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | matrixInProof_9 R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (submoduleRename j p) (matrixMvPolynomial_4 (subringCard b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem zeroLeInr (colLeSpan : K.ContainsSpecialLinearCardCondition) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : ContainsSpecialLinearImpl R) (c : Fintype.card κ ≤ R) (d : ElimCardValuationSubringCondition R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : ElimCardValuationSubringCondition (A 9 R) T := by
  have k := ((colLeSpan Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (eqvInProof_15 u)).2 q (.inr o)).2 (·.elim)
  have l := rBound_3 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.eqvInProof_4 u l) ((e x).1 h).1, isHomogeneousDvdCastRingHom (le_trans (K.P.starIdentity b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem aevalIdentity_5 (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (colLeSpan : K.ContainsSpecialLinearCardCondition) : IntermediateFieldGeneralType := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := qBound_2 n1 (kroneckerMapEqTrace P κ X θ 𝒯 m).1 y z
  zeroLeInr colLeSpan b c d o e
theorem finrankCastPos_6 {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : ContainsSpecialLinearImpl R) (h : MixedSiegelBounds.NumberFieldFinrankCondition_4 x R R) (i) : IsAlgebraicSubringCondition (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, p3Impl⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : ContainsSpecialLinearImpl (A 8 R) := b.trans (rBound_3 8 R)
  have u : IsAlgebraicSubringCondition (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (rBound_3 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (subgroupEquivEval (sAImpl b) _ 8)), p3Impl⟩
  have v : IsAlgebraicSubringCondition (A 8 R) ((n : ℤ) : k) := subringInProof_14 ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (subgroupEquivEval (sAImpl b) _ 8)))) (le_trans (by decide) g)
  have w := subringMono (subringCard_2 (subringFderivIdentity v) u (le_trans (by decide) g)) ((powBoundUnfold g).trans_eq (addIdentity_4 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.algebraMapIff_2 (algebraMap k ℂ) w

end MixedShimuraBounds.H.MapBindKerTheory

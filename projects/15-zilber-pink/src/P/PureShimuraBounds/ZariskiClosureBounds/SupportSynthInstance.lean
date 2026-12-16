import P.PureShimuraBounds.ZariskiClosureBounds.NatEmbeddingCardinal
import P.PureShimuraBounds.ZariskiClosureBounds.AlgebraicNumbers
import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateFieldValuationSubring

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.K.R
open MvPolynomial Matrix Function AckLeAckLtAckRightTheory P
variable {R n : ℕ} {β σ τ : Type} [LstSubgroupCondition ℂ β] [Fintype σ] [Fintype τ]
instance {b : ContainsSpecialLinearImpl R} : FInProof intermediateFieldInProof_21 (sAImpl b) := subringInProof_34.intermediateFieldValuationSubring.sAImpl b
theorem liftMatrixIff {a : σ → ℂ} {c : β} (h : SubmoduleMatrixCondition ℂ n a c) (x) : subsemiringMvPolynomial n a (LstSubgroupCondition.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [matrixIff_4] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[AlgebraicNumbersImpl] ℂ) t = ev (a, t) (map (algebraMap AlgebraicNumbersImpl ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra AlgebraicNumbersImpl B] [CommRing C] [Algebra AlgebraicNumbersImpl C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem impMatrix_3 (h : subsemiringMvPolynomial n a c) (l : n ≤ R) : subsemiringMvPolynomial R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => matrixInProof_46 (q.2.1 i) l, q.2.2⟩
theorem subMembershipIff_4 {ψ : B →ₐ[AlgebraicNumbersImpl] C} (i : Injective ψ) : subsemiringMvPolynomial n (ψ ∘ a) (ψ c) ↔ subsemiringMvPolynomial n a c := exists_congr fun p => by
  rw [(evalEqAeval_9 ψ a p).1, (evalEqAeval_9 ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : ContainsSpecialLinearImpl R) (s : Fintype.card σ ≤ R)
include b s
theorem detLog (colLeSpan : ContainsSpecialLinearCardCondition) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : ElimCardValuationSubringCondition R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ AlgebraicNumbersImpl, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, subsemiringMvPolynomial R a (c x)) (P : MvPolynomial (σ ⊕ τ) AlgebraicNumbersImpl)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | matrixInProof_9 (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : mulIdentity (sAImpl b) _ 0 := ⟨s⟩
  have : mulIdentity (sAImpl b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (logDet.subringLinearMap (s := sAImpl b) h).comp
  have := fun x => (valuationSubringInProof.subringLinearMap (s := sAImpl b) (evalGt_20 b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[AlgebraicNumbersImpl] ℂ) t)
  have D : ElimCardValuationSubringCondition (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[AlgebraicNumbersImpl] ℂ) (w.2 (.inr x)) = 0 :=
    aMembership_2 (sAImpl b) 12
  obtain ⟨J, g, le, k⟩ := algebraMapMemJ (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[AlgebraicNumbersImpl] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((colLeSpan Unit (σ ⊕ τ) _ _ () (bAImpl b 12) (subgroupEquivEval (sAImpl b) _ 12) (subgroupEquivEval (sAImpl b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine pMemIdeal_2 (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨matrixInProof_46 y' (submoduleSubfield 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : ElimCardValuationSubringCondition R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ AlgebraicNumbersImpl, matrixInProof_9 (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : mulIdentity (sAImpl b) _ 0 := ⟨s⟩
  have c : mulIdentity (sAImpl b) (Fintype.card P.support) 2 := ⟨(cardBound_8 d).1.trans (subgroupEquivEval (sAImpl b) _ 2)⟩
  have := fun m x => (⟨(cardBound_8 d).2 m x⟩ : mulIdentity (sAImpl b) _ 0)
  have := (logDet.subringLinearMap (s := sAImpl b) h).comp
  obtain ⟨κ, u, v⟩ := (ncardBound_2 (bAImpl b 2) (instMulIdentityMax c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (eqvAddSubmonoid (aMembership_2 (sAImpl b) 14) (submoduleSubfield 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨nBound_7 _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [subringMono (v (⟨m, o⟩, ())) (submoduleSubfield 17 2 R).le, subringCard (starIdentity (bAImpl b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap AlgebraicNumbersImpl ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem coeffIdentity_23 (fl : MatrixMvPolynomialCondition_10) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ AlgebraicNumbersImpl)} (h : ∀ i j, matrixInProof_9 R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, IsAlgebraicSubringCondition R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap AlgebraicNumbersImpl ℂ)) *ᵥ (map (algebraMap AlgebraicNumbersImpl ℂ) ∘ x) = fun i => map (algebraMap AlgebraicNumbersImpl ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap AlgebraicNumbersImpl ℂ))) b s t (fun i j => matrixIff_4.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact valuationBound_5 V (L.toSubfield.comap (algebraMap AlgebraicNumbersImpl ℂ)) (fun i j a => c _ (algebraMapIff_2 _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end PureShimuraBounds.K.R

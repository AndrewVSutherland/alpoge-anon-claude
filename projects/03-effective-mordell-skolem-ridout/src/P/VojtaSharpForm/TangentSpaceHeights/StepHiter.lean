module
public import P.VojtaSharpForm.TangentSpaceHeights.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace MonotoneFamCondition

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hvImpl⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hvImpl⟩

theorem famInProof_5 (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.FamImpl g w) :
    E.FamImpl g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize h (hw.2.2 l)⟩

theorem isIntegralInProof_5 {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have symplecticGroupInProof_18 : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, symplecticGroupInProof_18 y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem isIntegralInProof_3 {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem famGtAlgebraicIndependent (E : FieldCharZeroCharZeroQuotData) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.FamImpl g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamImpl g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hform : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [hform]
    refine ⟨hz.1.trans hg, ?_, fun k => algOfSize hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [hform]
    exact hi.comp e e.injective
  · intro i
    rw [hform]
    exact isIntegralInProof_3 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end MonotoneFamCondition

open MonotoneFamCondition

theorem stepHiter : MonotoneFamCondition := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have hiterImpl : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.FamImpl g c → E.FamImpl g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamImpl (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact famGtAlgebraicIndependent E (hiterImpl 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact famGtAlgebraicIndependent E (hiterImpl _ g) hz hi
    have hNeInProof : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := hNeInProof
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have hcardImpl : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.FamImpl (F g) c := famInProof_5 E (hle g) hc
    have hz' : E.FamImpl (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, hMap_8, hfam, hind, hint⟩ := ih (F g) {i // i ≠ j} z' hcardImpl hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, hMap_8 k i' * (n i' : ℤ) else hMap_8 k ⟨i, h⟩
    have hform : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (hMap_8 k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, hMap_8 k i' * (n i' : ℤ)
          else hMap_8 k ⟨i, h⟩) = hMap_8 k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (hMap_8 k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (hMap_8 k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [hform, Function.iterate_succ_apply]
      exact hfam
    · rw [hform]
      exact hind
    · rw [hform]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (hMap_8 k i : E.K) * z' i)
      have hMvPolynomialLeMax : IsIntegral A (z j) := by
        refine isIntegralInProof_5 (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact hMvPolynomialLeMax
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ hMvPolynomialLeMax)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end Arithmetic.V.EffectiveForm.SizeCalculus

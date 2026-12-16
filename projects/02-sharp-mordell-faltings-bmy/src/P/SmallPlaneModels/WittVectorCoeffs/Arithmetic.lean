module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

private lemma algebraMapNeZero_13 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : Transcendental k x) (b : k) : x - algebraMap k K b ≠ 0 :=
  fun h => hx (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap b)

private lemma algebraMapIdentity_634 {k K : Type} [Field k] [Field K] [Algebra k K]
    {R : K →ₗ[k] k} {x : K} {B : Set k} (hR : TranscendentalTranscendentalRegData k R x B) (n : ℕ) :
    ∀ L : List k, L.length = n → L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hB
  obtain ⟨b, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  have hb : b ∈ B := hB b List.mem_cons_self
  by_cases hM : ∀ c ∈ M, c = b
  · have hrep : b :: M = List.replicate (M.length + 1) b :=
      List.eq_replicate_iff.2 ⟨rfl, by simpa using hM⟩
    rw [hrep, List.map_replicate, List.prod_replicate, List.length_replicate]
    by_cases hM0Impl : M = []
    · subst hM0Impl
      simpa using hR.one b hb
    · have h2 : 2 ≤ M.length + 1 := by
        have := List.length_pos_of_ne_nil hM0Impl
        omega
      rw [hR.high b hb _ h2]
      simp [hM0Impl]
  · push Not at hM
    obtain ⟨b', hHint_4, hNeInProof⟩ := hM
    set f : k → K := fun c => x - algebraMap k K c
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hHint_4
    set M' := s ++ t
    have permInProof_11 : List.Perm (b :: s ++ b' :: t) (b :: b' :: M') := List.perm_middle.cons b
    have hlen : (b :: s ++ b' :: t).length = M'.length + 2 := by simp [M']; omega
    have hB' : ∀ c ∈ M', c ∈ B := fun c hc => hB c (by simp [M'] at hc ⊢; tauto)
    have hMulEqLeMaxRight_3 : b' ∈ B := hB b' (by simp)
    have hvalImpl (c : k) (hc : c ∈ B) : R (f c * (M'.map f).prod)⁻¹ =
        if M'.length + 1 = 1 then 1 else 0 := by
      have := ih (M'.length + 1) (by simp [M'] at hn ⊢; omega) (c :: M') rfl (List.cons_ne_nil _ _)
        (by simpa [hc] using hB')
      simpa using this
    have hP : (M'.map f).prod ≠ 0 := List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun c _ => algebraMapNeZero_13 hR.transcendental c)
    have hfb : f b ≠ 0 := algebraMapNeZero_13 hR.transcendental b
    have hTranscendentalDistinct : f b' ≠ 0 := algebraMapNeZero_13 hR.transcendental b'
    have hsplit : (f b * (f b' * (M'.map f).prod))⁻¹ =
        (b - b')⁻¹ • ((f b * (M'.map f).prod)⁻¹ - (f b' * (M'.map f).prod)⁻¹) := by
      have hd : algebraMap k K (b - b') ≠ 0 := by
        rw [map_ne_zero]
        exact sub_ne_zero.2 hNeInProof.symm
      rw [Algebra.smul_def, map_inv₀]
      field_simp
      simp only [f, map_sub]
      ring
    rw [← List.cons_append, (permInProof_11.map f).prod_eq, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, hsplit, map_smul, map_sub, hvalImpl b hb, hvalImpl b' hMulEqLeMaxRight_3,
      sub_self, smul_zero, hlen]
    simp

theorem arithmeticInProof_254 : AlgebraMapProdCondition :=
  fun _ _ _ _ _ _ _ _ hR L hL hB => algebraMapIdentity_634 hR L.length L rfl hL hB

end Arithmetic.CurveReduction.RootParFinrankBoundJacData

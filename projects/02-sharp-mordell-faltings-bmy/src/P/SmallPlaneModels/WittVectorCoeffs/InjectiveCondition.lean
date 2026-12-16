module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem unfoldEqInProof_51 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (arithmeticInProof_53 r T i j l).map f = arithmeticInProof_53 (f ∘ r) T i j l := by
  unfold arithmeticInProof_53
  split_ifs <;> simp

private theorem evalEqOne_8 {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (arithmeticInProof_53 (arithmeticInProof_24 a) T i j l').eval (arithmeticInProof_24 a (l, i, j, i)) *
      (if l' ∈ T then arithmeticInProof_24 a (j, i, l, l') else arithmeticInProof_24 a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold arithmeticInProof_53
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, arithmeticInProof_24]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, arithmeticInProof_24]
    field_simp
    ring

private theorem aevalEqAlgebraMap_64 {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (arithmeticInProof_53 (arithmeticInProof_24 a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold arithmeticInProof_53
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, arithmeticInProof_24, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, arithmeticInProof_24, map_div₀]
    field_simp
    ring

private theorem addMemSubmodule_9 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : LevelSubmoduleMonoLevelData k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ submoduleInProof_121 F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem submoduleMembership_179 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : LevelSubmoduleMonoLevelData k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (hinImpl : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    arithmeticInProof_53 r T i j l ∈ submoduleInProof_121 F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold arithmeticInProof_53
  split_ifs with h
  · convert addMemSubmodule_9 F (F.mono (by norm_num) (neg_mem (hinImpl h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert addMemSubmodule_9 F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem injectiveCondition : InjectiveCondition_5 :=
  fun _ _ _ => ⟨fun _ _ _ _ => unfoldEqInProof_51, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    evalEqOne_8 ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    aevalEqAlgebraMap_64 t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ hinImpl hout =>
    submoduleMembership_179 F hinImpl hout⟩

end Arithmetic.CurveReduction.RootParFinrankBoundJacData

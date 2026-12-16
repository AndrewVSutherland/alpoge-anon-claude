module
public import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def elimInr_9 : elimInr (depInProof_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def matrixZMod : idealMvPowerSeries K (depInProof_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))

theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natDegreeBound p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h4 : depInProof_17 (m + 1) 4 = m + 1 := by simp [depInProof_17]
  rw [natDegreeBound, show (elimInr_9 m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem elimInrEqOne : natDegreeBound p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound, show (elimInr_5 (m + 1)).1 = (6, 0) from rfl, show depInProof_17 (m + 1) 6 = 1 by simp [depInProof_17]]
  simp [hp]

theorem matrixZModMemSubmoduleDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Impl : ω 6 = 1) : matrixZMod p K m ∈ submoduleDep_2 p _ K ω 1 := by
  have hu := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
  have ho := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
  rw [show (elimInr_9 m).1.1 = 4 from rfl, h4, one_mul, elimInrEqOne_2] at hu
  rw [show (elimInr_5 (m + 1)).1.1 = 6 from rfl, h6Impl, elimInrEqOne, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem elimInrMemSubmoduleDep_2 {ω : Fin 7 → ℝ} (h6Impl : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : idealMvPowerSeries K (depInProof_17 (m + 1))) ∈ submoduleDep_2 p _ K ω k := by
  have h := depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show (elimInr_5 (m + 1)).1.1 = 6 from rfl, h6Impl, elimInrEqOne, mul_one, mul_one] at h

theorem depIdentity_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : elimInr dep) (h : w.1.2 = 0) :
    algebraicIndependentEqZero dep K (wittVector_2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [algebraicIndependentEqZero, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVector_2,
    ← WittVector.constantCoeff_apply, map_intCast, aevalIdentity, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algebraicIndependentEqZero _ K (wittVector_2 p K (sig v e z)) (matrixZMod p K m) = matrixZMod p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have s4Impl : sig v e z (elimInr_9 m).1.1 = z 1 := rfl
  have synthInstanceCheckSynthOrder : sig v e z (elimInr_5 (m + 1)).1.1 = z 1 := rfl
  rw [matrixZMod, map_sub, map_pow, depIdentity_35 _ _ rfl, depIdentity_35 _ _ rfl, add_pow_char_pow, s4Impl, synthInstanceCheckSynthOrder,
    ← map_pow, hc]
  ring

theorem matrixZModMemSubmoduleDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matrixZMod p K m ^ i ∈ submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ := by
  have h : matrixZMod p K m ∈ submoduleDep_2 p _ K (valuationLtOne_2 ackMembership) 1 := matrixZModMemSubmoduleDep_2 (by simp [valuationLtOne_2, ackMembership]) (by simp [valuationLtOne_2, ackMembership])
  rw [submoduleDep_4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, wittVectorEqMatrixZMod]
  exact qMemSubmoduleDep_2 (qMemSubmoduleDep_5 (powMemDep_2 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : idealMvPowerSeries K (depInProof_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ submoduleDep_5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ) ⊓ submoduleDep_5 p _ K N) ⊔
      (submoduleDep_7 p _ K (valuationLtOne_2 {6}) g ⊓ submoduleDep_5 p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ submoduleDep_5 p _ K (N - k) := by
    have h := qMemSubmoduleDep_10 hB
    have hu := elimInrEqOne_2 (p := p) (m := m)
    convert h using 2
    rw [show (elimInr_9 m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (elimInr_9 m) ^ (p ^ m) = matrixZMod p K m + X (elimInr_5 (m + 1)) := by rw [matrixZMod, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show matrixZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * (k.choose i : idealMvPowerSeries K (depInProof_17 (m + 1))) * B =
    k.choose i • (matrixZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : matrixZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ submoduleDep_5 p _ K N := by
    have h := mulMemDep_9 (qMemSubmoduleDep (mulMemDep_3 (powMemDep_2 (matrixZModMemSubmoduleDep_2 (ω := 1) h1 rfl) i)
      (elimInrMemSubmoduleDep_2 (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact mulMemDep_5 (valueNonneg_21 ackMembership) (matrixZModMemSubmoduleDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := mulMemSubmoduleDep (valueNonneg_21 {6})
      (qMemSubmoduleDep_2 (qMemSubmoduleDep_5 (elimInrMemSubmoduleDep_2 (p := p) (K := K) (m := m) (by simp [valuationLtOne_2]) (k - i))) hg)
      (matrixZMod p K m ^ i * B)
    rwa [show X (elimInr_5 (m + 1)) ^ (k - i) * (matrixZMod p K m ^ i * B) =
      matrixZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := by
  rw [fIff, rename_X]
  rfl

theorem elimInrDvdFIff {A : idealMvPowerSeries K (depInProof 3 (m + 1))} {s : ℝ} (hA : A ∈ submoduleInProof_101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (succPos m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine powDvdA_2 fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (succPos m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [fIffEqElimInr] using map_dvd (fIff K m v) hA'

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory

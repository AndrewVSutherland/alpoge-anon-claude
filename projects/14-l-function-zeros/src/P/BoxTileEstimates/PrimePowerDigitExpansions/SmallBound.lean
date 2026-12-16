module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small
public import P.BoxTileEstimates.PrimePowerDigitExpansions.ModEqOfLtAddLeAddIffLeft
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Blank

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem smallSubmodule {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : MixedSampleSpace) :
    |(((L.q₀ : ℤ) * L.small (L.submoduleInProof_73 c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.submoduleInProof_18 k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, hyBImpl⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.submoduleInProof_18 k ∧
      0 ≤ L.small (L.submoduleInProof_73 c) (k + 1) ω ∧ L.small (L.submoduleInProof_73 c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.submoduleInProof_18 (k + 1), ?_, L.reprNonneg_3 _ h ω⟩
      simp only [submoduleInProof_18, u]
      obtain ⟨t, ht1Impl, ht2Impl⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [ht1Impl, ht2Impl]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.oneLeB; nlinarith)
    · have hknImpl : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [submoduleInProof_18, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.hAddBound_2; have := L.oneLeB; nlinarith)
      · rw [hknImpl, L.smallEqTop]
        exact_mod_cast L.submoduleNonneg_4 hc     ω
  obtain ⟨hy0, hMemSingletonIdentity⟩ := hyBImpl
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.submoduleInProof_18 k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.submoduleInProof_73 c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.submoduleInProof_73 c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.submoduleInProof_73 c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast hMemSingletonIdentity.le
    _ ≤ _ := hB'

theorem factorialBoundGt_4 : ∀ d k, L.n - k = d → k ≤ L.n → IsUniformLocal (submoduleInProof_2 (L.M k) (L.factorialBound k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := ExportDependsOnTheory.submoduleIndep L.indepIffValuationIdentity_2 (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.factorialBoundIdentity_4]
    apply ZMod.val_injective
    simp only [submoduleInProof_2, lieLeNorm, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have hknImpl : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.addEqSum_4 hknImpl
    have hsh := Indep.mvPolynomialDvdAeval hY (L.indepGtFactorialBound hknImpl).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : IsUniformLocal (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := IsUniformLocal.comp (L.indepIffBlank hknImpl) (f := ⇑(ZMod.castHom (L.submoduleDivisibility k) (ZMod L.s)).toAddMonoidHom)
        (cardEqFintypeCardCardSubtype _ (ZMod.ringHom_surjective (ZMod.castHom (L.submoduleDivisibility k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have hMatrixEqRhs := hsh.2.symm.mono
      (ExportDependsOnTheory.dependsOnGt (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    have hP := indepIff.2 ⟨hA, hsh.1, hMatrixEqRhs⟩
    have hR := ExportDependsOnTheory.submoduleIndep (ExportDependsOnTheory.submoduleIndep hP (zMod_126 L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, zModIdentity_111]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.factorialBound (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.reprNonneg_2 (by omega) ω).1).symm⟩
    have e1 : ((L.factorialBound k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.factorialBoundIdentity_3 hknImpl ω, hB]
      simp [lieLeNorm, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have topInProof_64 : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, submoduleInProof_2, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, topInProof_64]
    erw [RingEquiv.apply_symm_apply]
    simp only [submoduleInProof_2]
    rw [e1, map_intCast, Int.cast_natCast, zModIdentity_80]

theorem factorialBoundGt {k : ℕ} (hk : k ≤ L.n) : IsUniformLocal (submoduleInProof_2 (L.M k) (L.factorialBound k)) := by
  exact L.factorialBoundGt_4 _ k rfl hk

theorem factorialBoundIdentity_2 {k : ℕ} (hk : k ≤ L.n) : lieLeNorm (submoduleInProof_2 (L.M k) (L.factorialBound k)) = L.factorialBound k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.reprNonneg_2 hk ω
  simp only [lieLeNorm, submoduleInProof_2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem factorialBoundGt_2 {k : ℕ} (hk : k ≤ L.n) :
    IsDeterminedBy (L.factorialBound k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.factorialBoundGt_3 hk

theorem factorialBoundLeCard {k : ℕ} (hk : k < L.n) :
    eventProbability (fun ω => L.factorialBound k ω ≠ lieLeNorm (L.X k) ω + (L.s : ℤ) * L.factorialBound (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.factorialBoundGt (k := k + 1) (by omega)
  have hV : Indep (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.indepGtFactorialBound hk).symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (ExportDependsOnTheory.dependsOnGt (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have hM0Impl : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have hbdImpl : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.submoduleEqAdd_2 k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.hAddBound_2) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := submoduleZModLePow hY hV hbdImpl
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self hM0Impl.ne']] at h
  refine (ExportDependsOnTheory.propextSubmoduleEq fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.factorialBound (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.reprNonneg_2 (by omega) ω).1).symm⟩
  have hNatDegreeIdentity_8 : B < L.M (k + 1) := by have := (L.reprNonneg_2 (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.factorialBound k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.factorialBoundIdentity_3 hk ω, hB]
    have : lieLeNorm (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lieLeNorm]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : lieLeNorm (mvPolynomialPolynomial_2 (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [lieLeNorm, mvPolynomialPolynomial_2, submoduleInProof_2, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have e3Impl : lieLeNorm (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) ω = B := by
    rw [L.factorialBoundIdentity_2 (by omega)]; exact hB
  have hl : L.factorialBound k ω ≠ lieLeNorm (L.X k) ω + (L.s : ℤ) * L.factorialBound (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : lieLeNorm (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [lieLeNorm]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact iffModEqOfLtModLt _ _ (by rw [L.addEqSum_4 hk]; exact Nat.mul_pos hs0 hM1)
  have hr : lieLeNorm (mvPolynomialPolynomial_2 (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      lieLeNorm (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, e3Impl]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact iffModEqOfLtModLt _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.addEqSum_4 hk]
  exact addIff_10 _ _ _ _ hs0

theorem submoduleGt_9 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    IsUniformLocal (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 c) k)) := by
  have h := (Indep.mvPolynomialDvdAeval (L.indepIffBlank hk) (L.indepSmall c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.submoduleInProof_18 k))).1
  convert h using 1
  funext ω
  simp only [submoduleInProof_2, Equiv.coe_addRight]
  rw [L.smallIdentity _ hk ω]
  simp [lieLeNorm, ZMod.natCast_zmod_val]

theorem submoduleEqSmall {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    lieLeNorm (submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (L.submoduleInProof_73 c) k)) = L.small (L.submoduleInProof_73 c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.reprNonneg_3 (L.submoduleInProof_73 c) hk ω
  simp only [lieLeNorm, submoduleInProof_2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem smallGt (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    IsDeterminedBy (L.small (L.submoduleInProof_73 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.smallGt_2 c hk

theorem smallBound_2 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    eventProbability (fun ω => L.small (L.submoduleInProof_73 c) k ω ≠ lieLeNorm (L.X k) ω + (L.q₀ : ℤ) * L.small (L.submoduleInProof_73 c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.indepSmall c hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (ExportDependsOnTheory.dependsOnGt (L.small (L.submoduleInProof_73 c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := submoduleZModLePow (L.indepIffBlank hk) hind (L.smallSubmodule hc hk)
  have hN : ((L.submoduleInProof_18 k : ℝ) / L.u) / (L.submoduleInProof_18 k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.submoduleInProof_18 k : ℕ) := by simp only [submoduleInProof_18]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.submoduleInProof_73 c) k ω =
      lieLeNorm (mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.submoduleInProof_73 c) (k + 1) ω) ω := by
    intro ω
    rw [L.smallIdentity _ hk ω]
    simp [lieLeNorm, mvPolynomialPolynomial_2, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane

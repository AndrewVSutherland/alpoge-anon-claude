import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.MumfordTateHeights.EffectiveLieBounds.NsmulNonnegEven
import P.SiegelThetaBounds.ThetaNullValues.NatAddPure
import P.SiegelThetaBounds.ThetaNullValues.ExistsCharZeroSubmodule
import P.SiegelThetaBounds.ThetaNullValues.Shift2
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.hPowIdentity_8
theorem lamEven : ThetaGaloisOrbits.LinearOrderedCommGroupWithZeroLam_2 := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have le1Impl : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have le2Impl : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have mapsToIdentity : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact le1Impl _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact le1Impl _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact le2Impl _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have analyticAtInProof : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 analyticAtInProof
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.cardEqSum (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (le1Impl Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (le2Impl Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (le2Impl P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (le2Impl P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.cardEqSum (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (le1Impl 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (le2Impl (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (le2Impl (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ logLeNatAbs c := valueEqZero_15 (Γ := Γ) ▸ (logLePow one_ne_zero c0).2 c1
  have Q : matrixInProof_56 (fun a => logLeNatAbs (ψ a)) (logLeNatAbs c + logLeNatAbs c) := ⟨add_nonneg cp cp,
    fun a => congrArg logLeNatAbs (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [mulBoundInProof_5, h0, c0] using (logLePow (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [mulBoundInProof_5, h0, c0] using (logLePow (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have dvdRflAlg : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' dvdRflAlg le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' dvdRflAlg le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n B1Impl h1 h2 hm => ?_⟩
  · rw [← logLePow (h0 _) (by simp [h0, c0]), mulBoundInProof_5 (by simp [c0]) (h0 _), subEqCard_2 c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, mapsToIdentity]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← logLePow (by simp [h0]) (by simp [h0, c0]), mulBoundInProof_5 (by simp [c0]) (h0 _), subEqCard_2 c0, subEqCard_2 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.existsCharZeroIsAlgClosed.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← logLePow (h0 _) (by simp [h0, c0]), mulBoundInProof_5 (by simp [c0]) (by simp [h0]), subEqCard_2 c0, subEqCard_2 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have constantZeroImpl : B ≠ 0 := (zero_lt_one.trans_le B1Impl).ne'
    have bp : 0 ≤ logLeNatAbs B := valueEqZero_15 (Γ := Γ) ▸ (logLePow one_ne_zero constantZeroImpl).2 B1Impl
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → logLeNatAbs (ψ a) ≤ logLeNatAbs B ∧ -logLeNatAbs (ψ a) ≤ logLeNatAbs B := fun a h => by
      have := (logLePow one_ne_zero (mul_ne_zero constantZeroImpl (h0 a))).2 h.2
      rw [valueEqZero_15, mulBoundInProof_5 constantZeroImpl (h0 a)] at this
      exact ⟨(logLePow (h0 a) constantZeroImpl).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have toAffinePoint := mul_ne_zero constantZeroImpl c0
    constructor
    · rw [← logLePow (h0 _) (pow_ne_zero _ toAffinePoint), subEqCard_2 toAffinePoint, mulBoundInProof_5 constantZeroImpl c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.mprInProof p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← logLePow one_ne_zero (mul_ne_zero (pow_ne_zero _ toAffinePoint) (h0 _)), valueEqZero_15, mulBoundInProof_5 (pow_ne_zero _ toAffinePoint) (h0 _),
        subEqCard_2 toAffinePoint, mulBoundInProof_5 constantZeroImpl c0]
      have := Q.existsCharZeroIsAlgClosed.mprInProof p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end OptimalSubvarieties.hPowIdentity_8
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
variable {g r M : ℕ}
theorem addBound_526 (subIsSymm : MatrixCoreConditionCondition) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, mulNotMemNonunits (M * L) c₀ T a ∈ A) →
    (∀ k, matrixInProof_49 (2 * (M * L)) k ∈ A ∧ ν (matrixInProof_49 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (idealMvPowerSeries_2 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : LtImpl (g + r), ∃ m : LtImpl g, ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) ≠ 0) →
    (∀ c, ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : LtImpl (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (mulNotMemNonunits (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : LtImpl g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := by
  obtain ⟨e, hAddSubgroupConst, tr⟩ := hPowIdentity_8.lamEven
  refine ⟨3 * ((e + 2) * e), by rw [hAddSubgroupConst], ?_⟩
  clear hAddSubgroupConst
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB powMemMem onePointSubfield mul triImpl nz hupImpl ⟨U, ⟨⟨U₀, U1Impl, U2Impl⟩, submonoidInProof_8⟩, lo⟩ a n hn
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have S := matrixInProof_318 subIsSymm analyticAtInProof c₀ hT n0
  have co := sigmaIdentity_2 hM hL c₀ T
  generalize mulNotMemNonunits (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have hltInProof : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : LtImpl (g + r) → Γ := fun a => ν (u a)
  have idealEqTop : ∀ {a b k}, u a = matrixInProof_49 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (onePointSubfield k).1 _ (powMemMem b), (onePointSubfield k).2, one_mul]
  have red : ∀ (a : LtImpl (g + r)) (m : LtImpl g), ∃ c : idealMvPowerSeries_2 g → Fin 4, φ (a + l • inrGtEqMatrix m) = φ (a + l • inrGtEqMatrix fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (idealEqTop (S.mapsToIdentity _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, inrGtIdentity, mapSmulElim]; module
  choose cm hcmImpl using fun a : LtImpl (g + r) => Finite.exists_max fun c : idealMvPowerSeries_2 g → Fin 4 => φ (a + l • inrGtEqMatrix fun i => ((c i : ℕ) : ℤ))
  let ψ : LtImpl (g + r) → Γ := fun a => φ (a + l • inrGtEqMatrix fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : LtImpl (g + r)) (m : LtImpl g), φ (a + l • inrGtEqMatrix m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (hcmImpl a c)
  have aMemIntermediateField_2 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show inrGtEqMatrix (r := r) (0 : LtImpl g) = 0 from (toFunMapAdd_5 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (sigmaInProof o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := hupImpl (o, fun i => ⟨q * cm ((-(4 * l)) • up (sigmaInProof o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [hltInProof, mul_smul, ← mapSmulElim, ← hltInProof]
    rfl
  have finsuppStrictBound : (-(4 * l)) • up (g := g) (sigmaInProof (none : Ox r)) = 0 :=
    aEqB_19 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, sigmaInProof])
  obtain ⟨-, t2, t3Impl, univPiFinset⟩ := tr _ _ Γ (l • toFunMapAdd_5 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have modelInProof : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (powMemMem a) (powMemMem b)) (powMemMem c)) (powMemMem d), by
          rw [mul _ (mul_mem (mul_mem (powMemMem a) (powMemMem b)) (powMemMem c)) _ (powMemMem d), mul _ (mul_mem (powMemMem a) (powMemMem b)) _ (powMemMem c),
            mul _ (powMemMem a) _ (powMemMem b)]⟩
      obtain ⟨i, hi⟩ := triImpl _ (modelInProof a b c d).1 _ (fun i => mul_mem (onePointSubfield _).1 (modelInProof _ _ _ _).1) (S.cardEqSum a b c d y h)
      rw [(modelInProof _ _ _ _).2, mul _ (onePointSubfield _).1 _ (modelInProof _ _ _ _).1, (onePointSubfield _).2, one_mul, (modelInProof _ _ _ _).2, mul_smul] at hi
      exact ⟨relIndexIdentity i, hi⟩, le, fun a => ⟨_, rfl⟩, finsuppStrictBound ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := U1Impl.2 m
      choose k hk using h
      have := lo _ (U2Impl c hc)
      rw [← co, finsuppStrictBound, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • inrGtEqMatrix _
      rw [← mapSmulElim, ← mapSmulElim, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have z1Impl : 1 ≤ K * B := one_le_mul hK hB
  have lieInProof_7 : ∀ o, ψ ((-(4 * l)) • up (sigmaInProof o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (sigmaInProof o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ z1Impl)), by
      obtain ⟨c, hc⟩ := submonoidInProof_8 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((aMemIntermediateField_2 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • inrGtEqMatrix _ = _
      rw [mapSmulElim, ← hl']; module⟩
  have e1 : ∀ i : Fin r, sigmaInProof (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [sigmaInProof, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (sigmaInProof (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine aEqB_19 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, sigmaInProof, a1, h.ne]
    · simp [up, sigmaInProof, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := univPiFinset r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ z1Impl)) (fun i => e1 i ▸ lieInProof_7 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ lieInProof_7 _
      · rw [add_comm]; exact e2 i' i h ▸ lieInProof_7 _) (by simpa [hN'] using hn)
  have ePImpl : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [sumEqAlgebraMap fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [ePImpl] at s1 s2
  have sh : ∀ m : LtImpl g, φ (N • a + l • inrGtEqMatrix m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • inrGtEqMatrix m) := fun m => by
    obtain ⟨k, hk⟩ := lowIdentity_3 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • inrGtEqMatrix m + (2 * (2 * l)) • inrGtEqMatrix (degreeOfEqMinpoly a))
    refine Eq.trans (congrArg φ ?_) ((idealEqTop hk).trans (idealEqTop (S.mapsToIdentity _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', mvPowerSeriesIdentity a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨s3Impl, s4Impl⟩ := t3Impl a N
  have inlInr_2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ z1Impl ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero inlInr_2
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(aMemIntermediateField_2 a).trans (le_of_pow_le_pow_left₀ inlInr_2 zero_le' (s3Impl.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' inlInr_2).1 (s2.trans ((mul_le_mul' le_rfl s4Impl).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
theorem inrLeValuation_2 (subIsSymm : MatrixCoreConditionCondition) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : LtImpl (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (mulNotMemNonunits (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : LtImpl g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := by
  obtain ⟨e, hAddSubgroupConst, h⟩ := addBound_526 subIsSymm
  refine ⟨e, hAddSubgroupConst, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrixEqM analyticAtInProof, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (matrixInProof_318 subIsSymm analyticAtInProof c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [mapSmulElim, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end OptimalSubvarieties.ThetaGaloisOrbits.K
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10 Bd PbImpl powBoundInProof)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem existsCharZeroSubmodule_2 (subIsSymm : MatrixCoreConditionCondition) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ detEqUniv g r,
    OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : elimAddCases g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, HsImpl T (N * ξ i) X (2 ^ X)) → w ≠ 0 → HsImpl T w 1 1 → 0 < D →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, ∃ f, submoduleInProof_10 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : LtImpl (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = mulNotMemNonunits L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ subringInProof_15 T ∧ HsImpl T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, hAddSubgroupConst, inrLeValuation⟩ := inrLeValuation_2 subIsSymm
  obtain ⟨e', hAddBound_60, gb⟩ := addBound_526 subIsSymm
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [hAddSubgroupConst, hAddBound_60], ?_⟩
  clear hAddSubgroupConst hAddBound_60
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx inlInr_2 hEqInProof_56 hξ finsuppStrictBound hw D0Impl ⟨U, hU, inv⟩ hY L a y hL ha hy
  have mvPowerSeriesDegree : j w ≠ 0 := (map_ne_zero j).2 finsuppStrictBound
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = mvPolynomialInProof_8 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have submoduleMatrix : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have b1Impl : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O submoduleMatrix)).2 (IntegralClosureBounds.oneBound_41 _ N)
    have b2Impl : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O mvPowerSeriesDegree)).2 ((O.valuation_le_one_iff _).2 h2))
    have b3Impl : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O submoduleMatrix), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact inrLeValuation g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ b1Impl) b2Impl) (fun c => hx c ▸ (b3Impl _).trans
        ((le_self_pow₀ b1Impl D0Impl.ne').trans (le_mul_of_one_le_right' b2Impl))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, efImpl⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O mvPowerSeriesDegree) X), mul_one, ← map_pow,
        ← map_pow j, ← efImpl, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (IntegralClosureBounds.valuationLePow_8 b1Impl b3Impl (IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hEImpl : e' * (r ^ 2 + 1) = E' at hY
  have subringInProof_117 : (2 * N) ^ Y * w ^ Y * y ∈ subringInProof_15 T := IntegralClosureBounds.aMemO.2 fun O hO => by
    obtain ⟨O, rfl⟩ := hPowIdentity_8.comapEqW j O
    have h2 : j w ∈ O := IntegralClosureBounds.aMemO.1 hw.1 _ hO
    have := (vb O (fun i => IntegralClosureBounds.aMemO.1 (hξ i).1 _ hO) h2 _ r (inrLeMul M ha)).1
    rw [mulIdentity_173 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (addIdentity_21 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (addIdentity_21 (pos O submoduleMatrix) (IntegralClosureBounds.oneBound_41 _ N) (show D * E ≤ Y by omega)))
      (addIdentity_21 (pos O mvPowerSeriesDegree) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨subringInProof_117, mul_mem hw.1 subringInProof_117, fun φ ρ r1 r2 => ?_⟩
  by_cases pairIdentity : val φ w = 0
  · rw [IntegralClosureBounds.algebraMapInProof_2 φ hw.aMembership (IntegralClosureBounds.aMembership_6 subringInProof_117), pairIdentity, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := existsSubringValuationSubring (j.comp (subringInProof_12 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.aMembership⟩ mvPowerSeriesDegree
    (by rwa [← IntegralClosureBounds.valInProof])
  replace hψ : ∀ b ∈ subringInProof_12 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (IntegralClosureBounds.valInProof φ hb).symm⟩
  have analyticAtInProof : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : subringInProof_12 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : LtImpl (g + r), mulNotMemNonunits (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : LtImpl g, 1 ≤ O.valuation (mulNotMemNonunits (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => IntegralClosureBounds.valuationEqOne_69 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, IntegralClosureBounds.subringMembership_4 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).aMembership⟩) (h1 ⟨w, hw.aMembership⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N inlInr_2.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      IntegralClosureBounds.valuationEqOne_69 mvPowerSeriesDegree (h1 ⟨w, hw.aMembership⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have powMemMem : ∀ a, mulNotMemNonunits (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have subsetAdjoinMemRangeSelf_2 : ∀ i, ξ i ∈ subringInProof_12 T := fun i => IntegralClosureBounds.aMembership_16 inlInr_2 (hξ i).aMembership
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 pairIdentity
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have hAevalEqDFunLike : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (powBoundInProof X) (one_le_pow₀ r1)
  have hCardEqPolynomialIdentity : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (IntegralClosureBounds.valuationLeMul_2 φ inlInr_2 (subsetAdjoinMemRangeSelf_2 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, inlEqZero, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have hCardEqPolynomialIdentity_2 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ hAevalEqDFunLike D0Impl.ne').trans (le_mul_of_one_le_left (by positivity) (powBoundInProof D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ inlEqZero))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (hAevalEqDFunLike.trans hCardEqPolynomialIdentity_2)) powMemMem (fun k => by
      have onePointSubfield := mem _ fun O _ _ => matrixMemO_2 analyticAtInProof k O
      exact ⟨onePointSubfield, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← IntegralClosureBounds.valuationEqUnder ψ onePointSubfield, matrixEqM analyticAtInProof, IntegralClosureBounds.valuationEqOne]) (by positivity))⟩)
    (fun p hp q hq => by simp only [IntegralClosureBounds.algebraMapInProof_2 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, IntegralClosureBounds.algebraMapInProof_2 ψ (natCast_mem A _) hp, IntegralClosureBounds.padicValNatIdentity,
        IntegralClosureBounds.algebraMapEqSum ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, powMemMem _⟩,
        (IntegralClosureBounds.valInProof ψ (powMemMem _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (subsetAdjoinMemRangeSelf_2 _)).2]; exact (hCardEqPolynomialIdentity _).trans hCardEqPolynomialIdentity_2)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, efImpl⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) efImpl
      simp only [IntegralClosureBounds.algebraMapInProof_2 φ (subsetAdjoinMemRangeSelf_2 _) (IntegralClosureBounds.aevalMemAdjoin _ subsetAdjoinMemRangeSelf_2 f), IntegralClosureBounds.mvPolynomialIdentity_3 φ subsetAdjoinMemRangeSelf_2, IntegralClosureBounds.valuationEqUnder φ hw.aMembership, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (subsetAdjoinMemRangeSelf_2 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ hAevalEqDFunLike hCardEqPolynomialIdentity⟩ _ r (inrLeMul M ha)).1
  have submoduleSubfield_4 := powMemMem ((M : ℤ) • a)
  rw [mulIdentity_173 hM, ← hy] at this submoduleSubfield_4
  rw [hEImpl, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have isAdicCompleteIdeal_2 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ subringInProof_12 T := mul_mem hw.aMembership (mul_mem (natCast_mem _ _) (pow_mem hw.aMembership Y))
  rw [← (hψ _ (mul_mem hw.aMembership (IntegralClosureBounds.aMembership_6 subringInProof_117))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, IntegralClosureBounds.algebraMapInProof_2 ψ (hψ _ isAdicCompleteIdeal_2).1 submoduleSubfield_4, (hψ _ isAdicCompleteIdeal_2).2, IntegralClosureBounds.algebraMapInProof_2 φ hw.aMembership (mul_mem (natCast_mem _ _)
    (pow_mem hw.aMembership Y)), IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ _) (pow_mem hw.aMembership Y), IntegralClosureBounds.valuationEqUnder φ hw.aMembership, IntegralClosureBounds.padicValNatIdentity, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hEqInProof_56) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at hAevalEqDFunLike
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end OptimalSubvarieties.ThetaGaloisOrbits.K
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10 Bd PbImpl powBoundInProof)
open SiegelModularVarieties.GaloisOrbitLemmas.I (submoduleMemCard)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem mPosSubmoduleZMod (subIsSymm : MatrixCoreConditionCondition) (uniformPoints_3 : MvPolynomialCondition_4) (aut : F.SubfieldCountableCondition) : ContainsSpecialLinearCharZero_9 := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀ _
  classical
  have M0 := mPos lv
  obtain ⟨E, hAddSubgroupConst, hE⟩ := existsCharZeroSubmodule_2 subIsSymm r
  let submoduleZMod_11 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (elimAddCases g r M) + g + X) * E
  let q := Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))
  have toNNRealInProof_4 : SiegelOptimalBounds.addSubgroupInProof_6 _ submoduleZMod_11 := ((((((((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).add
    (SiegelOptimalBounds.addSubgroupInProof_6.const _)).add (SiegelOptimalBounds.addSubgroupInProof_6.const g)).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul (SiegelOptimalBounds.addSubgroupInProof_6.const E))
  have b1Impl := (SiegelOptimalBounds.addSubgroupInProof_6.const 32).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow 2)
  have b2Impl := (SiegelOptimalBounds.addSubgroupInProof_6.const (8 * M ^ 2)).mul (b1Impl.pow q)
  obtain ⟨c, hCard_10, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((((toNNRealInProof_4.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul toNNRealInProof_4)).add ((((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add (SiegelOptimalBounds.addSubgroupInProof_6.const 3)).mul
    toNNRealInProof_4)).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul (b1Impl.mul (b2Impl.mul b2Impl)))).add ((SiegelOptimalBounds.addSubgroupInProof_6.const (m + 1)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul
      ((((SiegelOptimalBounds.addSubgroupInProof_6.const 4).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).pow (g + g)).mul ((((SiegelOptimalBounds.addSubgroupInProof_6.const 8).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).pow r))))
  have hCardBoundIdentity := MixedSiegelBounds.R.cardBound_29 hB₀ hg₀ hr₀ hOneBound_23
  have hCardBoundIdentity_2 : q ≤ SiegelOptimalBounds.E 2 R₀ := MixedSiegelBounds.R.cardBound_105 (hB₀.E 1) (MixedSiegelBounds.R.addBound_37 hB₀ hg₀ hr₀)
  refine ⟨c, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hB₀ ?_) (by norm_num); rw [hCard_10, hAddSubgroupConst]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)), ?_⟩
  clear hCard_10 hAddSubgroupConst hCardBoundIdentity hCardBoundIdentity_2
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨logLeSubmodule, finsuppAntidiagIffDegree, ⟨Q, sQ, eQImpl⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, n2Impl, ez, euImpl⟩, ok⟩
  have c1 := hc X logLeSubmodule
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have analyticAtInProof := odd.pos
  obtain ⟨rtImpl, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have finsuppStrictBound : w ≠ 0 ∧ HsImpl T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨finsuppAntidiagIffDegree.basis.1.ne_zero 0, HsImpl.existsArithmeticAbelianHeights 0⟩, ⟨one_ne_zero, HsImpl.ackMembership.mono zero_le_one le_rfl⟩]
  let U : Bool → LtImpl (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have constantCoeffEqAdd : ∀ b, cond b G.T' G.T ∈ detEqUniv g r ∧ OptimalSubvarieties.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = mulNotMemNonunits l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (euImpl c).1, fun a => (sU a).1⟩, ⟨s2, n2Impl, fun c => (euImpl c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : submoduleInProof_39 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (constantCoeffEqAdd b).1 (constantCoeffEqAdd b).2.1 _ L T ξ G.j
    _ w N X _ (submoduleZMod_11 X) (constantCoeffEqAdd b).2.2.1 finsuppAntidiagIffDegree.pos finsuppAntidiagIffDegree.le finsuppAntidiagIffDegree.hs finsuppStrictBound.1 finsuppStrictBound.2 (by omega)
    (by simpa only [← eQImpl] using submoduleEqCond ty sQ le_rfl b) le_rfl l a _ analyticAtInProof (inrLeMul_2 ha) ((constantCoeffEqAdd b).2.2.2 a)
  generalize submoduleZMod_11 X = Y at hU c1
  have subringInProof_80 : ∀ k, G.ζ l k ∈ subringInProof_15 T := fun k => IntegralClosureBounds.aMemO.2 fun O _ => by
    obtain ⟨O, rfl⟩ := hPowIdentity_8.comapEqW G.j O
    exact ValuationSubring.mem_comap.2 (rtImpl k ▸ matrixMemO_2 analyticAtInProof k O)
  have int : ∀ b a, submoduleInProof_39 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ subringInProof_15 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (IntegralClosureBounds.subringMembership_6 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (submoduleMatrix_5 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | submoduleInProof_39 l a} ∪ G.U' l '' {a | submoduleInProof_39 l a})
  have toXInProof : ∀ E : IntermediateField (submoduleMatrix_5 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, IntegralClosureBounds.intermediateFieldSubsetAdjoinMem T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have inlInr_2 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 finsuppAntidiagIffDegree.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × valuationSubringTotalDegree g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if submoduleInProof_39 l (aevalEqCoeff p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (aevalEqCoeff p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, rtImpl, rtImpl, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, submoduleInProof_39 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := submoduleEqMul_5 analyticAtInProof (matrixInProof_318 subIsSymm analyticAtInProof c₀ (constantCoeffEqAdd b).1 (constantCoeffEqAdd b).2.1) ha
        rw [← rtImpl, ← (constantCoeffEqAdd b).2.2.2, ← (constantCoeffEqAdd b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero finsuppStrictBound.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero inlInr_2)))
          (pow_ne_zero _ finsuppStrictBound.1)) (mul_assoc w _ _ ▸ toXInProof E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ inlInr_2 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (toXInProof (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have fd : FiniteDimensional (submoduleMatrix_5 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨subringInProof_80, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨lieInProof_7.ne'⟩
    have pr := OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot lieInProof_7
    have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (submoduleMatrix_5 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | submoduleInProof_39 l a} ∪ G.U' l '' {a | submoduleInProof_39 l a})
    have e : G.K l T ξ = K.restrictScalars (submoduleMatrix_5 T) := by
      rw [IntermediateField.adjoin_adjoin_left, subgroupInProof_3.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have hFiniteDimensionalIdentity_3 : FiniteDimensional (submoduleMatrix_5 T) K := fd
    have addSubmonoidInProof_2 : FiniteDimensional E K := Module.Finite.right (submoduleMatrix_5 T) E K
    have rk := OfAssociativeAlgebraOfAssociativeTheory.rankLeAdjoin (D := Fin (32 * l ^ 2) × matrixInProof_16 g r M l × matrixInProof_16 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = mapDomainEqDegree c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = mapDomainEqDegree c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := OfAssociativeAlgebraOfAssociativeTheory.existsAutFieldRange aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := existsElimPowBound uniformPoints_3 subIsSymm lv analyticAtInProof s1 n1 (σ := s) (ez ▸ fx _) fun c => (euImpl c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := existsElimPowBound      uniformPoints_3 subIsSymm lv analyticAtInProof s2 n2Impl (σ := s) (ez ▸ fx _) fun c => (euImpl c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, rtImpl, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (submoduleMatrix_5 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have b1Impl : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have b2Impl : Fintype.card (matrixInProof_16 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b1Impl _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (finsuppAntidiagIffDegree.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1Impl (Nat.mul_le_mul b2Impl b2Impl)))
  · intro l' hl'
    obtain ⟨valuePosCastPosEq, hOddOfDvdNat⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right analyticAtInProof
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [rtImpl, valuePosCastPosEq, matrixInProof_49, matrixInProof_49]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, submoduleInProof_486 ha p, G.j.injective (by rw [(sU _).1, (hOddOfDvdNat _).1, mulIdentity_173 p0])⟩))
    · exact sub _ (.inr ⟨_, submoduleInProof_486 ha p, G.j.injective (by rw [(sU _).2, (hOddOfDvdNat _).2, mulIdentity_173 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (finsuppAntidiagIffDegree.hs i).mono (by omega) ((Bd.evalEqSuccAbove X).le (by omega))
    · refine HsImpl.mono (D := 0) (B := 1) ⟨subringInProof_80 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (powBoundInProof _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← IntegralClosureBounds.valuationEqUnder φ (IntegralClosureBounds.aMembership_6 (subringInProof_80 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, rtImpl, matrixEqM analyticAtInProof, map_one]), IntegralClosureBounds.valuationEqOne]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((Bd.evalEqSuccAbove _).le (by omega))
      · exact HsImpl.aevalIff (by positivity)
end OptimalSubvarieties.ThetaGaloisOrbits.K
end

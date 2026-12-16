import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.MumfordTateHeights.EffectiveLieBounds.NsmulNonnegEven
import P.MumfordTateHeights.EffectiveLieBounds.FderivEqAdd
import P.MumfordTateHeights.EffectiveLieBounds.BlockDiagonalNegCast
import P.MumfordTateHeights.EffectiveLieBounds.ResidualByPow
import P.MumfordTateHeights.EffectiveLieBounds.MvPolynomialGt
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.hPowIdentity_8
theorem leRflLam : ThetaGaloisOrbits.LinearOrderedCommGroupWithZeroLam := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem addBound_522 (subIsSymm : MatrixCoreConditionCondition) (tr : LinearOrderedCommGroupWithZeroLam) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : toLexInProof g M), 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, mulNotMemNonunits (M * L) c₀ T a ∈ A) →
    (∀ k, matrixInProof_49 (2 * (M * L)) k ∈ A ∧ ν (matrixInProof_49 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (idealMvPowerSeries_2 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : LtImpl (g + r), ∃ m : LtImpl g, ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) ≠ 0) →
    (∀ c, ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : LtImpl (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (mulNotMemNonunits (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : LtImpl g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (mulNotMemNonunits (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • inrGtEqMatrix m)) := by
  obtain ⟨e, e6, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end OptimalSubvarieties.ThetaGaloisOrbits.K
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open OptimalSubvarieties.ThetaValueBounds (polynomialMvPolynomial_3 dNotMemAdjoin MatrixSubmoduleArithmeticAction)
open SiegelModularVarieties.IntegralClosureBounds (PbImpl)
variable {g r M : ℕ}
theorem submoduleExt_12 : ThetaValueBounds.Ext → EffectiveLieBounds.ElimCardPolynomialCondition := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, submoduleInProof_8, gc⟩, -, continuousLinearMapInProof, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.maxIdentity.1
  have B := submoduleInProof_8 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.overSpec σ (by
    rw [SiegelModularVarieties.InrInlCondition.mvPolynomialEqPow, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : submoduleAddSubmonoid (g + r), baseVarInProof ε ∧ CoreCondition (2 * M) (coeffMembership ε.1) 1 ∧ arithmeticActionImpl γ.1 T₁ = arithmeticActionImpl ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.idealIdentity_2 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, InrInlCondition.coreCondition_18 a, (InrInlCondition.arithmeticActionIdentity_11 _ _).symm⟩
  have prodEqMul : SrcTgtPureClsData σ T (arithmeticActionImpl ε.1 T₁) fun N => ε.1 * u N := ((continuousLinearMapInProof g r).1 _ _ _ _ m).2.1 _ _ _
    ((continuousLinearMapInProof g r).2 ε e0 (colIdentityMemValuationSubring.coreCondition (G.maxIdentity.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ prodEqMul⟩
theorem submoduleExt_14 : ThetaValueBounds.Ext → ThetaValueBounds.ContainsSpecialLinearSpanBound_2 := by
  rintro ⟨-, -, -, -, -, ⟨-, b1Impl, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, e6, gb⟩ := addBound_522 InrInlCondition.castNeZeroNe_4 hPowIdentity_8.leRflLam
  replace e6 : e ≤ R₀ := e6.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (idealMvPowerSeries_2 g → Fin 2) + (g + 1)) * e, (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((b1Impl g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × elimAddCases g r M × elimAddCases g r M => ν (![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2)
  obtain ⟨R, eRImpl⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2) := ⟨_, rfl⟩
  rw [← eRImpl] at hR
  have tendstoGtAtTop : ∀ a b, ν (OptimalSubvarieties.co M T a / OptimalSubvarieties.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := tendstoGtAtTop (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [rtImpl, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have analyticAtInProof : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (idealMvPowerSeries_2 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrixEqM analyticAtInProof, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sumLeCard_10 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (matrixInProof_318 InrInlCondition.castNeZeroNe_4 analyticAtInProof c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [mapSmulElim, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => tendstoGtAtTop _ _)
    ((vIdentity_3 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.totalDegreeEqAeval, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (tendstoGtAtTop (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (inrGtEqMatrix x + up (-(N : ℤ) • m))) n (inrLeMul M (by
      simp only [Pi.smul_apply, Pi.add_apply, inrEqZero_3, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [mulIdentity_173 hM, InrInlCondition.mulIdentity_432, ← addIdentity_435 four_pos, ← finrankIdentityEqAdd b1Impl hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (idealMvPowerSeries_2 g → Fin 2))))).trans ?_))
  rw [eRImpl, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × elimAddCases g r M × elimAddCases g r M => ν ((![1, 1 / 2] p.1 * rtImpl (OptimalSubvarieties.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem submoduleExt_13 : ThetaValueBounds.Ext → ThetaValueBounds.ContainsSpecialLinearNumberField_8 := by
  rintro ⟨-, -, -, -, -, ⟨-, b1Impl, -⟩, -⟩ g r M hM R₀ hR hg hr naturalInProof_41
  classical
  obtain ⟨c, matrixInProof_11, hc⟩ := (((ConstLtTwoPowSelfCondition.const 2).mul (ConstLtTwoPowSelfCondition.idImpl.pow 2)).mul (((ConstLtTwoPowSelfCondition.const 2).mul (((ConstLtTwoPowSelfCondition.const M).mul ConstLtTwoPowSelfCondition.idImpl).pow 2)).pow
    (Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨c, matrixInProof_11, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have analyticAtInProof : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot p2
  let s : LtImpl (g + r) → ℂ := fun a => linearIndependentEqInl T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := toLexInProof g M × (idealMvPowerSeries_2 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → LtImpl (g + r) := fun p => (M : ℤ) • (inrGtEqMatrix (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → LtImpl (g + r) := fun p => (N : ℤ) • InrInlCondition.elimAddCases_2 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (fderivEqAdd d.2 (a₁ p)) / s (fderivEqAdd d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := subIdentity_137 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (fderivEqAdd d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (InrInlCondition.statement_eq_proof_type hT.1 analyticAtInProof (hd a).1 (hd a).2))
    obtain ⟨i, hi, condInr⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact condInr
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have b0Impl : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : idealMvPowerSeries_2 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (b0Impl _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (b0Impl _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((b1Impl g r).1 T hT).2.2.2 M (none, c₀)).2, finrankIdentityEqAdd b1Impl hT hN, InrInlCondition.addIdentity_11 hM, addIdentity_435 hN M, mul_comm N,
      InrInlCondition.statement_eq_proof_type hT.1 hN (b := inrGtEqMatrix (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨inrGtEqMatrix y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          inrGtIdentity, mapSmulElim]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), addIdentity_435 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end OptimalSubvarieties.ThetaGaloisOrbits.K
end
section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7)
variable {g r : ℕ}
theorem elimCardLeTransLe (h0 : submoduleField) (h1 : PolynomialMonicCondition) : sInfAlg ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := EffectiveLieBounds.existsNumberFieldFinrank ⊥
  have a := EffectiveLieBounds.aevalIdentityEqNatAbs h0 ⊥ (x := 2) (by simp) (-1)
  have b := EffectiveLieBounds.aevalIdentityEqNatAbs h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ dNotMemAdjoin ν ![(1 : ℂ), 1] := le_trans (by simp) (leCiSupFiniteRangeLe ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [EffectiveLieBounds.aevalIdentity_26, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def ElimCardPolynomialCondition_2 (g r M b : ℕ) : Prop := (∀ T ∈ detEqUniv g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : Pt (g + r)) k, EffectiveLieBounds.polynomialInProof_3 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : snocLast) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ AlgImpl Z ∧
      sInfAlg Z ≤ C + sInfAlg (rtImpl (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, SubringLamCondition k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (polynomialMvPolynomial_3 T (finrankIdentity N x) m / ϑ)
theorem submoduleExtMaxIdentity (E : Ext) (h0 : submoduleField) (h1 : PolynomialMonicCondition) {g r M R₀ : ℕ} (valuationLtOne : EffectiveLieBounds.TwoFamGenSymData g M) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : ElimCardPolynomialCondition_2 g r M (SiegelOptimalBounds.E 2 R₀) := by
  have smImpl := ThetaGaloisOrbits.K.submoduleExt_12 E g M valuationLtOne
  obtain ⟨c₁, 𝒯, G⟩ := valuationLtOne
  have M0 := G.maxIdentity.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ detEqUniv g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, b1Impl, he⟩ := ThetaGaloisOrbits.K.submoduleExt_14 E g R₀ hR hg
  obtain ⟨c, b2Impl, hc⟩ := ThetaGaloisOrbits.K.submoduleExt_13 E g r M M0 R₀ hR hg hr hM
  have hC := elimCardLeTransLe h0 h1
  refine ⟨ne, e + c, 1, (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))), fun T k mulIdentity_5 N n 𝓜 inlInr_2 hm => ?_⟩
  have := mulIdentity_5.2.1
  have := EffectiveLieBounds.existsNumberFieldFinrank k
  obtain ⟨c₀, n0⟩ := (off T mulIdentity_5.1).2 none
  have one : rtImpl (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T mulIdentity_5.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, derivationMvPolynomial, z, hvImpl⟩ := hc T k N 𝓜 inlInr_2 fun σ f => smImpl r T k σ mulIdentity_5 f
  have a2 : AlgImpl ![(1 : ℂ), 1 / 2] := (algInProof_2 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨z1Impl, z2Impl⟩ := h1.2.2 _ _ _ _ a2 (algInProof_2 h0 (ne T mulIdentity_5.1) mulIdentity_5.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    derivationMvPolynomial.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, z1Impl, by rw [z2Impl]; linarith,
    fun x m h => ⟨hvImpl c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × elimAddCases g r M × elimAddCases g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (leCiSupFiniteRangeLe ν _ 0).trans (he r M G.maxIdentity.2.1 M0 T mulIdentity_5.1 c₀ n0 N n x m inlInr_2 (hm m h) Γ ν t p)
  rw [powLeTotalDegree] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (leCiSupFiniteRangeLe ν _ (0, (none, c₀), (none, c₀)))) l))
end OptimalSubvarieties.hPowIdentity_8
end
section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7)
variable {g r : ℕ}
theorem hqnImpl : Ext → submoduleField → PolynomialMonicCondition → OnePointCenterInvariantCondition → EffectiveLieBounds.ElimCardContainsSpecialLinear_3 := by
  intro E h0 h1 grpOverEqSpan g M valuationLtOne r R₀ hR hg hr hM
  have M0 : 0 < M := valuationLtOne.elim fun _ x => x.elim fun _ y => y.maxIdentity.1
  obtain ⟨ne, c, C, toAffinePoint, boundedDegreeMvPolynomial_6, V⟩ := submoduleExtMaxIdentity E h0 h1 valuationLtOne hR hg hr hM
  obtain ⟨c₁, matrixInProof_11, b₁⟩ := (((((ElimInlCondition_2.const (2 * M)).mul (ElimInlCondition_2.idImpl.pow 2)).add ElimInlCondition_2.starIdentity).pow c).add
    (((ElimInlCondition_2.const (c * (r ^ 2 + 1))).mul (ElimInlCondition_2.const (C + 1 + Fintype.card (elimAddCases g r M)))).add
      ((ElimInlCondition_2.starIdentity.mul ElimInlCondition_2.idImpl).pow (Fintype.card (idealMvPowerSeries_2 g))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨c₁, matrixInProof_11, fun T k α D mulIdentity_5 natDegreeEqEval ⟨D0Impl, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.matrixIdentity_5.2.1 g r).1 ℚ).1 α).1 natDegreeEqEval
  have hT := mulIdentity_5.1
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  obtain ⟨eT, hTMembership, -⟩ := (E.matrixIdentity_5.2.2.1 g r).1 T hT
  have e' := ((E.matrixIdentity_5.2.2.1 g r).2.1 _ hτ (morGt T) _ hTMembership).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', upTop, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, t3Impl, -⟩ := (E.matrixIdentity_5.2.2.1 g r).2.1 _ hτ' (toR γ * morGt T + matrixInProof_4 b)
    (ssImpl T + matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T))) (hTMembership.add (IsSymm.map
    ((hs.map _).add ((((E.matrixIdentity_5.1 g r).1 ℝ 0 0 0 0 0 (matrixInProof_4 b) (toR γ * morGt T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have SubfieldCountableCondition_3 : (D : ℚ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have hNeDistinct_5 : (D : ℝ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have en : ∀ p q, mulMembership γ b s (e3Impl g r p) (e3Impl g r q) = A (e3Impl g r p) (e3Impl g r q) / D := fun p q => by
    have := congrFun (congrFun hA (e3Impl g r p)) (e3Impl g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ SubfieldCountableCondition_3]
  let A₀ : matrixSymplecticGroup g ℤ := of fun i j => A (e3Impl g r (.inl i)) (e3Impl g r (.inl j))
  let B : OptimalSubvarieties.subringInProof_9 g r ℤ := of fun i j => A (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))
  let S : subalgebraInProof_3 r ℤ := of fun i j => A (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j)))
  have a0 : derivationInProof A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ SubfieldCountableCondition_3]; rfl
  have b0Impl : ∀ i j, matrixInProof_4 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [matrixInProof_4, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, castIdentity (matrixInProof_12 (matrixInProof_4 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : matrixInProof_4 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((matrixInProof_4 b)ᵀ * J (Fin g) ℝ * matrixInProof_4 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← toRIdentity_9, matrixInProof_4, map_apply, this]
      simp only [toR, matrixInProof_4, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := dotProductMulVecMulVecTransposeEq_3 (matrixInProof_4 b *ᵥ toSubmoduleInProof m) (matrixInProof_4 b *ᵥ toSubmoduleInProof m)
    rw [castIdentityEqToSubmodule, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, mulIdentity_371,
      show coeffEqSign (matrixInProof_4 b *ᵥ toSubmoduleInProof m) (matrixInProof_4 b *ᵥ toSubmoduleInProof m) = 0 by linarith, smul_zero, add_zero]
    simp only [toSubmoduleInProof, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : matrixSymplecticGroup g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have logBound_4 : ∀ X : matrixSymplecticGroup g ℤ, derivationInProof X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), toRIdentity_9] at this
  have continuousLinearMapInProof : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (derivationInProof A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have subgroupInProof_2 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : matrixSymplecticGroup g ℤ) i j / D := fun i j => by
    have : toR (derivationInProof (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [logBound_4, map_neg, map_mul, map_mul, ← logBound_4 (J _ _), derivationIdentity_37, tr, map_neg, map_mul, map_mul, ← tr (J _ _), toRIdentity_9,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, derivationInProof, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ hNeDistinct_5]
  obtain ⟨σ, n, x, hValueNonneg_29, key⟩ := grpOverEqSpan.1 g A₀ D D0Impl (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change derivationInProof _ = derivationInProof _
      have : derivationInProof A₀ᵀ = (derivationInProof A₀)ᵀ := rfl
      rw [logBound_4, logBound_4, map_mul, map_mul, map_zsmul, ← logBound_4, ← logBound_4, ← logBound_4, this, a0, derivationIdentity_37, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, upTop, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ continuousLinearMapInProof))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ hNeDistinct_5] at key
  have inlInr_2 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hAevalIdentityMulIdentity, fd, le, derivationMvPolynomial, aevalIdentity_14, posOfNeZero, hZImpl, ok⟩ := V T k mulIdentity_5 (2 * M * D ^ 2) r (Finset.univ.image evalIff_4)
    (Nat.pos_of_ne_zero inlInr_2) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [evalIff_4]
      · simp only [evalIff_4, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 t3Impl
  obtain ⟨valuePosCastPosEq, ht⟩ := addBound_220 (k := k') h1 posOfNeZero (div_ne_zero hValueNonneg_29 hAevalIdentityMulIdentity) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := finrankIdentityIdentity_12 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := finrankIdentityIdentity_12 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ evalIff_4 p.1)
    rw [← finrankIdentityEqMatrix B b0Impl, finrankLeTotalDegree] at e2
    obtain ⟨a₃, e3Impl⟩ := finrankIdentityIdentity_12 (N := D * (M * D)) ⟨2, by ring⟩ inlInr_2 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← finrankIdentityEqMatrix _ subgroupInProof_2] at e3Impl
    have e4 : finrankIdentity (M * D) a₁ + finrankIdentity (M * D) a₂ = toR γ *ᵥ finrankIdentity (2 * M * D ^ 2) a₃ := by
      rw [← e3Impl, mulVec_mulVec, continuousLinearMapInProof, one_mulVec, finrankIdentityIdentity_3]
    choose x' hx using fun m => finrankIdentityIdentity_12 (N := 2 * D ^ 2) ⟨M, by ring⟩ inlInr_2 (x m)
    have sh := toSubmoduleIdentity (castToBlocks γ (rankLeMinpoly T)) (finrankIdentity (M * D) a₁) (matrixInProof_4 b) (toR γ * morGt T) (ssImpl T + matrixInProof_12 (matrixInProof_4 s)) (evalIff_4 p.1)
    rw [e2, e4, iioIdentity _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, castIdentityIdentity (ssImpl T) (matrixInProof_12 (matrixInProof_4 s)), add_div, s0,
      SiegelModularVarieties.hPowIdentity_8.addEqMul] at sh
    have fin : σ / ϑ * co M (castToBlocks (mulMembership γ b s) T) p = ∑ m, ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-coeffEqSign (finrankIdentity (2 * M * D ^ 2) (x' m)) (finrankIdentity (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (polynomialMvPolynomial_3 T (finrankIdentity (2 * M * D ^ 2) (x' m + a₃)) (evalIff_4 p.1) / ϑ)))) := by
      have aevalMemSubmodule : matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) =
          matrixInProof_12 (matrixInProof_4 s) + matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [finrankIdentityIdentity_15 E M m', polynomialMvPolynomial_3, t1, t2, t3Impl, e1, aevalMemSubmodule, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have k1Impl := congrArg (· * (ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-coeffEqSign (toR γ *ᵥ finrankIdentity (2 * M * D ^ 2) a₃) (toR γ *ᵥ morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)) / 2 : ℝ) : ℂ) *
        (ex (castIdentity (ssImpl T) (evalIff_4 p.1) / 2) * ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (finrankIdentity (2 * M * D ^ 2) a₃ + morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)))
      simp only [Finset.sum_mul] at k1Impl
      refine Eq.trans (by ring) (k1Impl.trans (Finset.sum_congr rfl fun m _ => ?_))
      have eeImpl : OptimalSubvarieties.eeImpl (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sumIdentity_44 (rankLeMinpoly T) (finrankIdentity (2 * M * D ^ 2) (x' m)) (morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)) (finrankIdentity (2 * M * D ^ 2) a₃) g2
      rw [eeImpl, hx, polynomialMvPolynomial_3, finrankIdentityIdentity_3, ← castIdentity]
      linear_combination (ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (castIdentity (ssImpl T) (evalIff_4 p.1) / 2) * ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact SubringLamCondition.mprInProof _ fun m => SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, finrankIdentityEqOne (by positivity),
        one_pow]) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (powEqOne_18 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14
          (powEqOne_18 ⟨M ^ 2, by ring⟩ N2 _) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (finrankIdentityEqOne inlInr_2 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := mulIdentity_5.2.1
  obtain ⟨al, hIsAlgebraicIdentity⟩ := algInProof_2 h0 (ne T hT) mulIdentity_5.2.2.2
  have p0 := valueNonneg_117 h0 al
  have p1 := cardBound_123 h0 h1 al hIsAlgebraicIdentity
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have valuationLePow := (b₁ (D + 2) (by linarith)).2
  have q1Impl : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have q2Impl : ((Finset.univ : Finset (idealMvPowerSeries_2 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (idealMvPowerSeries_2 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht valuationLePow
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at valuationLePow
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have mvPolynomialInProof : (0 : ℝ) ≤ Fintype.card (elimAddCases g r M) := Nat.cast_nonneg _
  have q3Impl : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (idealMvPowerSeries_2 g) := by positivity
  have q4Impl : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, derivationMvPolynomial.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le mulIdentity_5.2.2.1, valuePosCastPosEq⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := q1Impl.trans (le_trans (le_add_of_nonneg_right (by positivity)) valuationLePow)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right valuationLePow (by linarith))
    have := mul_le_mul_of_nonneg_left (hZImpl.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg q3Impl p0, mul_nonneg q4Impl p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 mvPolynomialInProof]
end OptimalSubvarieties.hPowIdentity_8
end
section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open OptimalSubvarieties.EffectiveLieBounds (comapIffValuation_3)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7 isAlgebraicIff)
variable {g r : ℕ}
theorem extSubmoduleField (nz : MatrixIntermediateFieldCondition_7) : Ext → submoduleField → PolynomialMonicCondition → OnePointCenterInvariantCondition → EffectiveLieBounds.ContainsSpecialLinearSubmodule_6 → ElimCardContainsSpecialLinear := by
  intro E h0 h1 grpOverEqSpan continuousLinearMapProj g M valuationLtOne r R₀ hR hg hr hM
  obtain ⟨ne, c, C, toAffinePoint, boundedDegreeMvPolynomial_6, V⟩ := submoduleExtMaxIdentity E h0 h1 valuationLtOne hR hg hr hM
  obtain ⟨e, be, continuousLinearMapProj⟩ := continuousLinearMapProj g r R₀ hR hg hr
  obtain ⟨c₁, matrixInProof_11, b₁⟩ := ((ElimInlCondition_2.starIdentity.add (((((ElimInlCondition_2.const 4).mul ((ElimInlCondition_2.idImpl.pow e).pow 2)).mul ElimInlCondition_2.idImpl).add ElimInlCondition_2.starIdentity).pow c)).add
    ((((ElimInlCondition_2.const (2 * r * c)).mul ((((ElimInlCondition_2.const r).mul ElimInlCondition_2.idImpl).pow 2).add ElimInlCondition_2.ackMembership)).mul (ElimInlCondition_2.const (C + 2))).add
      ((ElimInlCondition_2.starIdentity.mul (ElimInlCondition_2.idImpl.pow e)).pow (Fintype.card (idealMvPowerSeries_2 g × Fin r))))).matrixAckMembership (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
  refine ⟨c₁, matrixInProof_11, fun T k X Y q v₀ U pt q0 qYImpl sp st mem => ?_⟩
  have hT := pt.1
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  have ContainsSpecialLinearPtsCondition : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have sumGtNorm := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at sumGtNorm
  obtain ⟨D, P, hD, pj, hU⟩ := continuousLinearMapProj _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have D0Impl := pj.1
  have hNeDistinct_5 : (D : ℝ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have q3Impl : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (idealMvPowerSeries_2 g × Fin r) := by positivity
  have q4Impl : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have q5 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ twoPos_5 => ?_⟩
  have a1 : ThetaFunctions.matrixInProof_4 (isAlgebraicIff ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) - (D : ℝ) • 1 := by
    ext i j
    simp only [ThetaFunctions.matrixInProof_4, isAlgebraicIff, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have normIff : ∀ {R : Type} [CommRing R] (A : matrixSymplecticGroup g R), valuationLePow (Fin r) (-A) = -valuationLePow (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, hValueNonneg_29, key⟩ := grpOverEqSpan.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨D0Impl, by
    have p3Impl : Pᵀ * valuationLePow (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (valuationLePow (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [normIff, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, p3Impl]
    rw [pj.2.2.1]; module, by
    have : valuationLePow (Fin r) (ofRealIdentity (rankLeMinpoly T)) * ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) = ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) * valuationLePow (Fin r) (ofRealIdentity (rankLeMinpoly T)) := pj.2.2.2
    change _ * ThetaFunctions.matrixInProof_4 _ = ThetaFunctions.matrixInProof_4 _ * _
    rw [a1, normIff]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show OptimalSubvarieties.matrixInProof_4 (isAlgebraicIff ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have inlInr_2 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hAevalIdentityMulIdentity, fd, le, derivationMvPolynomial, aevalIdentity_14, posOfNeZero, hZImpl, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero inlInr_2)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have b0Impl : ∀ i j, matrixInProof_4 (algebraMapIdentity_5 q v₀) i j = v₀ i j / q := fun i j => by simp [matrixInProof_4, algebraMapIdentity_5, div_eq_inv_mul]
  have prodIdentity_2 : ∀ (A : subalgebraInProof_3 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : idealMvPowerSeries_2 g × Fin r → ℤ,
      SubringLamCondition k' Z (r * a) (r * a) ((∏ j, subringInProof_7 (-J (Fin g) ℤ) (finrankIdentity N' fun i => x (i, j)) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T))
        fun i => comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := SubringLamCondition.inlMemInr (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => valuationStrictBound_2 (rankLeMinpoly T) (finrankIdentity N' fun i => x (i, j)) ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) *ᵥ toSubmoduleInProof fun i => A i j) *
        ex (castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := finrankIdentityIdentity_12 d inlInr_2 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := finrankIdentityIdentity_12 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ inlInr_2 (v₀ *ᵥ fun i => A i j)
      rw [← finrankIdentityEqMatrix v₀ b0Impl, finrankLeTotalDegree] at e2
      rw [intermediateFieldBound, toSubmoduleIdentity, e1, e2, ← finrankIdentityIdentity_3, mul_div_assoc]
      exact SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (finrankIdentityEqOne inlInr_2 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← hasSumGtFactorial, ← Finset.sum_div] at this
    simp only [rangeLeCard_2]
    exact this
  have polynomialMvPolynomial := ((MumfordTateBounds.jSquaredOneApply E.fr.hL1Impl E.fr.frameInProof_26 (MumfordTateBounds.inrLeCard E.fr.hL1Impl) g).2 _ hτ).1
  have hSubIffIdentity := nz _ _ _ _ g polynomialMvPolynomial (MumfordTateBounds.hasDerivAtGtEval g _ hτ)
  have two : ∀ A B : subalgebraInProof_3 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) - (D : ℝ) • 1) *ᵥ comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ SubringLamCondition k' Z (r * a) (r * a) F ∧
      SubringLamCondition k' Z (r * a + (Finset.univ : Finset (idealMvPowerSeries_2 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => hSubIffIdentity fun i => comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, k1Impl⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have k2Impl := k1Impl (comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at k2Impl
    refine ⟨_, _, ?_, prodIdentity_2 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      SubringLamCondition.mprInProof _ fun m => SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prodIdentity_2 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (valueNeZero_240 _)) (pow_ne_zero _ hAevalIdentityMulIdentity)
      have : finrankIdentity 2 (fun i => ((η j i : ℕ) : ℤ)) = ThetaFunctions.mulMemOfReal (η j) := by ext i; simp [finrankIdentity, ThetaFunctions.mulMemOfReal]
      rw [this]; exact mul_ne_zero (inrNeZero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← k2Impl]
      ring
  obtain ⟨r1, r2⟩ := valueEqZero_578 pj hU hχ mem
  have va : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℝ, comapIffValuation_3 (a + b) = comapIffValuation_3 a + comapIffValuation_3 b := fun _ _ => rfl
  have sumLeIsNonarchimedean : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℝ, comapIffValuation_3 (a - b) = comapIffValuation_3 a - comapIffValuation_3 b := fun _ _ => rfl
  have zeroLocusGt : ∀ (R : Type) [CommRing R] (A : subalgebraInProof_3 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have oneMemPow : ∀ i j, |(1 : subalgebraInProof_3 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, subfieldInProof_4, bindInProof, hSubGt_2, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [oneMemPow i j, twoPos_5 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [oneMemPow i j, twoPos_5 i j])) (by
      rw [zeroLocusGt, zeroLocusGt, map_add, map_sub, map_one, ← zeroLocusGt, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), sumLeIsNonarchimedean,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ hNeDistinct_5]
      module)
  obtain ⟨F', G', hcoordEach, hHcoordEachTwo_2, hHcoordEachTwo, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [zeroLocusGt, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (valueNeZero_240 _)] at e2
  have subIsSymm : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * intermediateFieldBound T (algebraMapIdentity_5 q v₀)).trace +
      (∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [castIdentityCast, castIdentityCast, zeroLocusGt, zeroLocusGt ℂ (1 - χ), map_add, map_sub, map_one, ← zeroLocusGt]
    simp only [transpose_add, transpose_sub, transpose_one, subIsSymm, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, SiegelModularVarieties.hPowIdentity_8.addEqMul, ← mul_assoc, mul_left_inj' (valueNeZero_240 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨valuePosCastPosEq, ht⟩ := addBound_220 (k := k') (x := ![1, β]) h1 posOfNeZero (mul_ne_zero (mul_ne_zero hValueNonneg_29 hcoordEach) subfieldInProof_4)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact hHcoordEachTwo.mul bindInProof, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact hSubGt_2.mul hHcoordEachTwo_2⟩)
  have := pt.2.1
  have p0 := valueNonneg_117 h0 (algInProof_2 h0 (ne T hT) pt.2.2.2.1).2
  have hAddEqLeAddRight : (q : ℝ) ≤ Y + 2 := by exact_mod_cast qYImpl.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, derivationMvPolynomial.trans (Nat.mul_le_mul_left _ ?_), by simpa using valuePosCastPosEq 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have q2Impl : ((Finset.univ : Finset (idealMvPowerSeries_2 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (idealMvPowerSeries_2 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have singleIdentity : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [singleIdentity, Nat.cast_add C] at sumGtNorm
    generalize r * a = b at ht sumGtNorm
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right sumGtNorm (by linarith))
    have := mul_le_mul_of_nonneg_left hZImpl e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg q3Impl p0, mul_nonneg q4Impl p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end OptimalSubvarieties.hPowIdentity_8
end
section
namespace OptimalSubvarieties.ProjectivizationRepTheory
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.EffectiveLieBounds
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition PolynomialMonicCondition Le algebraMapIdentity_5 intermediateFieldBound)
open OptimalSubvarieties.B (fderivGt finsuppAntidiagIffDegree evalIff_4 fderivEqZero cardIdentity_2)
variable {g r M : ℕ}
theorem submoduleExt_7 : ThetaValueBounds.Ext → submoduleField → PolynomialMonicCondition → ContainsSpecialLinearSubCondition_3 → subringMvPowerSeries → ThetaValueBounds.ElimCardContainsSpecialLinear → ElimCardContainsSpecialLinear_4 := by
  intro X h0 h1 killingFormEqZero hds beta g₁
  intro M valuationLtOne g₀ r R₀ hR hg₀ hg₁ hr naturalInProof_41
  obtain ⟨c₂, hMatrixMembershipLie, hb⟩ := beta g₁ M valuationLtOne r R₀ hR hg₁ hr naturalInProof_41
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := valuationLtOne.elim fun _ x => x.elim fun _ y => ⟨y.maxIdentity.1, y.maxIdentity.2.1⟩
  obtain ⟨c₁, hCardFactorialCardBound, ho⟩ := killingFormEqZero r R₀ hR hr
  have maxLeMaxRightMap := X.matrixIdentity_5.2.2.1
  have hNeInProof : ∀ {g : ℕ}, ∀ T ∈ detEqUniv g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (rankLeMinpoly T) hT.2).1 (morGt T *ᵥ finsuppAntidiagIffDegree o))
    exact ⟨i, by rw [B.morGtIdentity hT]; exact mul_ne_zero hi (B.valueNeZero _)⟩
  have hn0Impl : ∀ {g : ℕ}, ∀ T ∈ detEqUniv g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := hNeInProof T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, singleIdentity⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (elimAddCases g₁ r M) * Fintype.card (elimAddCases (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [singleIdentity, eA]; exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨k1Impl, k2Impl, k3, k4⟩ ⟨⟨_, hEvalEqBy, nInProof_4, tb⟩, _, sU, linearMapFstAdd⟩ ad hvImpl => ?_⟩
  choose c hc using hNeInProof T₁ t₁
  obtain ⟨S₁, hLogInProof_6, q₁⟩ := isSymmIdentity_2 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) maxLeMaxRightMap t₀ hLogInProof_6.neg
  obtain ⟨u₁, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := shift (M := M) maxLeMaxRightMap t₁ hLogInProof_6
  have ez := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ hLogInProof_6.neg
  rw [neg_neg] at ez
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [ez] at hz
  have hη : ∀ o, co M (T₁ + distBound_6 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [hNLeT_2, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← primrecGtUnpair] at ad
  rw [← wittVector] at hvImpl
  have hValuePos_3 := hc none
  clear primrecGtUnpair wittVector hNLeT_2 q₁ ez hc
  generalize co M T₁ (none, c none) = η at hη hValuePos_3
  generalize T₁ + distBound_6 g₁ S₁ = T at u₁ u4 hz hη ad hvImpl
  have hj : ∀ o x y, ∃ j, co M (T₀ + distBound_6 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (morSubalgebraEndGt T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + distBound_6 g₀ (-S₁)) i = co M (morSubalgebraEndGt T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = rtImpl (co M (morSubalgebraEndGt T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := hNeInProof _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [rtImpl, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := isAlgebraicAdjoin_2 h0 k4 (hn0Impl _ k1Impl)
  have z0 := valueNonneg_199 h0 az
  obtain ⟨axImpl, pxImpl⟩ := coordLeWithZero h1 az (hn0Impl _ u₀) hValuePos_3 hx
  obtain ⟨ar, pr⟩ := OptimalSubvarieties.ThetaValueBounds.I.algLeCard h1 az z0
  obtain ⟨ay, pyImpl⟩ := coordLeWithZero h1 ar (hn0Impl _ u₁) (inv_ne_zero hValuePos_3) hy
  obtain ⟨hAnalyticAtPiIffIdentity, pderivCMul⟩ := OptimalSubvarieties.ThetaValueBounds.I.algLeCard h1 ay (valueNonneg_199 h0 ay)
  have submatrixInProof : SubmoduleMatrixCondition k (co M (T₀ + distBound_6 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ hValuePos_3, e, e']; exact k4 j j'
  have ry : SubmoduleMatrixCondition k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero hValuePos_3), e, e']; exact div_mem (k4 _ _) (k4 _ _)
  obtain ⟨D, χ, D0Impl, D1, hχ, hL⟩ := ho L Y hEvalEqBy linearMapFstAdd
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D0Impl.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : Pt r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * ssImpl T).trace := ⟨_, rfl⟩
  have hIsSymmIdentity_2 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have uniformPointsIffValuationSubring : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [singleIdentity, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) uniformPointsIffValuationSubring
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have pairIdentity : matrixInProof_4 (algebraMapIdentity_5 1 (0 : OptimalSubvarieties.subringInProof_9 g₁ r ℤ)) = 0 := by ext i j; simp [matrixInProof_4, algebraMapIdentity_5]
  have step : ∀ (p : Fin r × Fin r) (K : snocLast), FiniteDimensional ℚ K → k ≤ K → ∃ K' : snocLast, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      AlgImpl ![1, ex (S₂ p.1 p.2 / 2)] ∧ sInfAlg ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (sInfAlg (rtImpl (co M T)) + 1) := by
    intro p K submoduleZMod_8 hXIdentity_3
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, submoduleZMod_8, hXIdentity_3 k3, fun i j => hXIdentity_3 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos uniformPointsIffValuationSubring))
      (sU.trans (Submodule.span_mono fun w ⟨w1Impl, Z, w2Impl, submoduleExpSym⟩ => ⟨w1Impl, Z, fun i j => (w2Impl i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), submoduleExpSym⟩))
      (fun w hw => by
        have := ad.2.2
        generalize ofRealIdentity (rankLeMinpoly T) = Jm at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, nInProof_4 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [pairIdentity, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have mvPolynomialSubring : intermediateFieldBound T (algebraMapIdentity_5 1 0) = ssImpl T := by
      rw [intermediateFieldBound, pairIdentity]; ext i j; simp [bkImpl, matrixInProof_12]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * intermediateFieldBound T (algebraMapIdentity_5 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.powEqI, mvPolynomialSubring, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have inlInr_2 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finiteDimensionalLeFinrank_4 K₁ inlInr_2 m₁
    have hAlgEqDivMem : AlgImpl ![1, ex (S₂ p.1 p.2 / 2)] := isAlgebraicAdjoin_2 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, hAlgEqDivMem, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ hAlgEqDivMem).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (valueNonneg_199 h0 hAlgEqDivMem) (Nat.one_le_cast.2 inlInr_2)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [valueNonneg_199 h0 hAnalyticAtPiIffIdentity]))))
  obtain ⟨K, submoduleZMod_8, hXIdentity_3, addSubmonoidInProof_2, toAffinePoint_10⟩ := differentialEqAevalAeval k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → elimAddCases g₀ r M → ℂ := fun p i => ex (fderivEqZero (finsuppAntidiagIffDegree i.1) p.1 * (S₂ p.1 p.2 * fderivEqZero (finsuppAntidiagIffDegree i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, fderivEqZero (finsuppAntidiagIffDegree i.1) j = 0 ∨ fderivEqZero (finsuppAntidiagIffDegree i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4]
      · simp only [fderivEqZero, finsuppAntidiagIffDegree, cardIdentity_2, evalIff_4, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.oneIdentity]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.oneIdentity]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, isDedekindDomainHeightOneSpectrum⟩ := shift (M := M) maxLeMaxRightMap t₀ (hLogInProof_6.neg.add hIsSymmIdentity_2)
  have vAddRingChar : co M (T₀ + distBound_6 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + distBound_6 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [isDedekindDomainHeightOneSpectrum, (shift maxLeMaxRightMap t₀ hLogInProof_6.neg).2.2.2.2, B.fderivGtIdentity, add_div, B.addEqMul, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, fderivGt, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have hUnivEqMul_2 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, hLogInProof_6.neg.add hIsSymmIdentity_2, ?_, hXIdentity_3, addSubmonoidInProof_2.trans ?_, ⟨v₀, submoduleZMod_8, hXIdentity_3 k3, fun i j => ?_⟩, ?_⟩
  · have := (submoduleMatrix_6 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (ssImpl T) ((maxLeMaxRightMap g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [hUnivEqMul_2, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right uniformPointsIffValuationSubring (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, toAffinePoint_10 p hp]
    rw [vAddRingChar, mul_div_mul_comm]
    exact mul_mem (hXIdentity_3 (submatrixInProof i j)) (div_mem (m i) (m j))
  · rw [vAddRingChar]
    refine (residualByPow h1 axImpl (hn0Impl _ u₀) (fun p => (step p k k2Impl le_rfl).elim fun _ h => h.2) (fun _ _ => B.valueNeZero _) he
      Finset.univ).2.trans ?_
    have w1Impl : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w2Impl : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have submoduleExpSym := one_le_pow₀ (n := a) w1Impl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w2Impl (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w1Impl (Nat.le_add_left _ _)))) (by linarith))
    have submoduleInProof_20 := pderivCMul.trans (mul_le_mul_of_nonneg_left (pyImpl.trans pr) (Nat.cast_nonneg _))
    rw [hUnivEqMul_2, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at submoduleInProof_20
    generalize Fintype.card (elimAddCases g₁ r M) * Fintype.card (elimAddCases (g₀ + g₁) r M) = q at submoduleInProof_20 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at submoduleExpSym ⊢
    have hValuationEqMax : sInfAlg (rtImpl (co M T)) + 1 ≤ ((q : ℝ) + 1) * (sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hValuationEqMax (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans submoduleExpSym)),
      mul_le_mul_of_nonneg_right submoduleExpSym z0]
end OptimalSubvarieties.ProjectivizationRepTheory
end

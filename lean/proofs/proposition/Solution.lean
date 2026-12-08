import Target

-- The positive representatives in the first block of a.
private def aBlock (r : ℕ) : ℕ :=
  if r = 0 then 2 else if r = 1 then 13 else 23

-- The other 27 representatives in the first block, in order.
private def bBlock (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r < 11 then r + 2 else if r < 20 then r + 3 else r + 4

private def a (n : ℕ) : ℕ := 30 * (n / 3) + aBlock (n % 3)

private def b (n : ℕ) : ℕ := 30 * (n / 27) + bBlock (n % 27)

private theorem a_mono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold a aBlock
  repeat' split
  all_goals omega

private theorem b_mono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold b bBlock
  repeat' split
  all_goals omega

private theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a aBlock
  repeat' split
  all_goals omega

private theorem b_pos (n : ℕ) : 0 < b n := by
  unfold b bBlock
  repeat' split
  all_goals omega

/-- Positive representatives, with 30 representing the zero class. -/
private def representative (x : ℕ) : ℕ := (x - 1) % 30 + 1

private theorem a_representative (n : ℕ) :
    representative (a n) = 2 ∨ representative (a n) = 13 ∨
      representative (a n) = 23 := by
  unfold representative a aBlock
  repeat' split
  all_goals omega

private theorem b_representative (n : ℕ) :
    representative (b n) ≠ 2 ∧ representative (b n) ≠ 13 ∧
      representative (b n) ≠ 23 := by
  unfold representative b bBlock
  repeat' split
  all_goals omega

private theorem disjoint (i j : ℕ) : a i ≠ b j := by
  intro hij
  have ha := a_representative i
  rw [hij] at ha
  have hb := b_representative j
  omega

private theorem covers (x : ℕ) (hx : 0 < x) : (∃ i, a i = x) ∨ (∃ j, b j = x) := by
  let q := (x - 1) / 30
  let r := representative x
  have hx' : x = 30 * q + r := by dsimp [q, r, representative]; omega
  have hr : 0 < r ∧ r ≤ 30 := by dsimp [r, representative]; omega
  by_cases h2 : r = 2
  · exact Or.inl ⟨3 * q, by
      have hmod : (3 * q) % 3 = 0 := by omega
      simp [a, aBlock, hmod]
      omega⟩
  by_cases h13 : r = 13
  · exact Or.inl ⟨3 * q + 1, by
      have : (3 * q + 1) % 3 = 1 := by omega
      simp [a, aBlock, this]
      omega⟩
  by_cases h23 : r = 23
  · exact Or.inl ⟨3 * q + 2, by
      have : (3 * q + 2) % 3 = 2 := by omega
      simp [a, aBlock, this]
      omega⟩
  by_cases h1 : r = 1
  · exact Or.inr ⟨27 * q, by
      have : (27 * q) % 27 = 0 := by omega
      simp [b, bBlock, this]
      omega⟩
  by_cases h12 : r < 13
  · right
    refine ⟨27 * q + (r - 2), ?_⟩
    have hmod : (27 * q + (r - 2)) % 27 = r - 2 := by omega
    have hquot : (27 * q + (r - 2)) / 27 = q := by omega
    simp only [b, hmod, hquot, bBlock]
    repeat' split
    all_goals omega
  by_cases h22 : r < 23
  · right
    refine ⟨27 * q + (r - 3), ?_⟩
    have hmod : (27 * q + (r - 3)) % 27 = r - 3 := by omega
    have hquot : (27 * q + (r - 3)) / 27 = q := by omega
    simp only [b, hmod, hquot, bBlock]
    repeat' split
    all_goals omega
  · right
    refine ⟨27 * q + (r - 4), ?_⟩
    have hmod : (27 * q + (r - 4)) % 27 = r - 4 := by omega
    have hquot : (27 * q + (r - 4)) / 27 = q := by omega
    simp only [b, hmod, hquot, bBlock]
    repeat' split
    all_goals omega

private theorem a_shift (q r : ℕ) : a (9 * q + r) = 90 * q + a r := by
  have hmod : (9 * q + r) % 3 = r % 3 := by omega
  simp only [a, hmod]
  omega

private theorem b_shift (q r : ℕ) : b (27 * q + r) = 30 * q + b r := by
  have hmod : (27 * q + r) % 27 = r % 27 := by omega
  simp only [b, hmod]
  omega

private theorem equation (n : ℕ) : a n = b (3 * n) + b (6 * n) := by
  -- Advancing n by nine shifts a by 90 and the two b terms by 30 and 60.
  let q := n / 9
  let r : Fin 9 := ⟨n % 9, by omega⟩
  have hn : n = 9 * q + (r : ℕ) := by dsimp [q, r]; omega
  have h3 : 3 * n = 27 * q + 3 * (r : ℕ) := by omega
  have h6 : 6 * n = 27 * (2 * q) + 6 * (r : ℕ) := by omega
  have firstBlock : ∀ i : Fin 9, a i = b (3 * (i : ℕ)) + b (6 * (i : ℕ)) := by decide
  have hr := firstBlock r
  calc
    a n = 90 * q + a r := by rw [hn, a_shift]
    _ = b (3 * n) + b (6 * n) := by rw [h3, h6, b_shift, b_shift]; omega

private theorem pair : KimberlingMoses6Solution 3 2 a b :=
  ⟨a_mono, b_mono, a_pos, b_pos, disjoint, covers, rfl, equation⟩

/-- The term 32 lies outside the modulo-24 classes of the initial terms 2, 13, 23. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hc := (claim 3 2 a b (by decide) (by decide) pair 32 (by decide)).mp ⟨3, rfl⟩
  obtain ⟨i, hi, hmod⟩ := hc
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact (by decide : ¬ _) hmod

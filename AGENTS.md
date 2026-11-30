# AI 協作規則

> 要上傳成果？先讀 [`INTAKE.md`](INTAKE.md)。

任何 AI 在這個 repo 新增或整理內容時，請遵守：

1. **新成果一律先進 `inbox/`**，除非明確被要求直接整理。
2. **檔名**：`YYYY-MM-DD_來源_簡述.md`，小寫英文或中文皆可，不要有空白（用 `-` 或 `_`）。
3. **每篇筆記都要 frontmatter**（格式見 `templates/research-note.md`），至少要有 `title`、`date`、`source`、`topic`、`status`。
4. **標註可信度**：引用要附連結；AI 自行推論的內容要標明「推論」，不要和有出處的事實混在一起。
5. **不要刪除別人的內容**。重複或過時的內容移到 `archive/`，並在 frontmatter 加 `superseded_by`。
6. **有矛盾就記下來**：不同 AI 的結論互相衝突時，寫進該主題 `README.md` 的「矛盾 / 待驗證」區塊，不要自行選一個。
7. **分類**：放在 `topics/<領域>/<主題>/`。領域名稱用小寫英文（`math`、`physics`、`cs`、`bio`、`chem`、`econ`、`humanities`…），要開新領域前先看看有沒有現成的可以用。
8. 整理完要更新 `INDEX.md`。

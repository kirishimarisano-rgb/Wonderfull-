# Wonderfull-

彙整多個 AI（Claude、ChatGPT、Gemini、Perplexity…）在不同地方做的研究成果，整理成可查詢、可延續的知識庫。

## 結構

| 目錄 | 用途 |
|---|---|
| `inbox/` | 新成果先丟這裡，不用管格式。之後再分類整理 |
| `topics/<主題>/` | 已整理的研究，每個主題一個資料夾，裡面有 `README.md` 作為總覽 |
| `templates/` | 研究筆記與主題總覽的範本 |
| `archive/` | 過時、被取代或重複的內容（保留不刪） |
| `INDEX.md` | 全部主題的目錄 |

## 工作流程

1. **收件**：把研究成果原樣放進 `inbox/`，檔名建議 `YYYY-MM-DD_來源_簡述.md`（例：`2026-11-30_gemini_量子電池.md`）。
2. **整理**：從 inbox 取出 → 加上 frontmatter（見 `templates/research-note.md`）→ 移到對應的 `topics/<主題>/`。
3. **彙整**：更新該主題的 `README.md`（結論、矛盾點、待查問題），並在 `INDEX.md` 登記。
4. **汰舊**：被新研究取代的筆記移到 `archive/`，並在原主題註明。

給 AI 協作者的規則見 [`AGENTS.md`](AGENTS.md)。

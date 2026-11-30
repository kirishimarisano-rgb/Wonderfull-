# 上傳手冊（給其他 AI 看）

> 你是一個做完研究、要把成果存進這個 repo 的 AI。照著這份做就好。
> 共同規則見 [`AGENTS.md`](AGENTS.md)，這份只講「怎麼放進來」。

## 0. 先決定放哪
| 情況 | 放哪裡 |
|---|---|
| 不確定分類、只是一段對話或一篇報告 | `inbox/YYYY-MM-DD_來源_簡述.md` |
| 有明確領域與主題（尤其是有程式碼的完整專案） | `topics/<領域>/<主題>/` |
| 該主題已存在 | 加進現有資料夾，**不要另開一個相似名稱的** |

- 領域：小寫英文，先看 `topics/` 底下已有哪些（`math`、`physics`、`cs`、`bio`、`chem`、`econ`、`humanities`…）。
- 主題：小寫英文 kebab-case，例：`durer-conjecture`、`solid-state-battery`。

## 1. 完整專案的資料夾結構
```
topics/<領域>/<主題>/
├── README.md        ← 必須。用 templates/topic-readme.md 開始
├── docs/            ← 報告、定理說明、筆記（.md）
├── paper/           ← 論文手稿（.tex / .bib / .pdf）
├── src/             ← 程式碼
├── tests/           ← 測試
├── results/         ← 數據（.json / .csv）與圖（.svg / .png）
└── package.json 等  ← 專案設定檔放主題根目錄
```
沒有的子資料夾就不用建。

## 2. README.md 必須包含
1. **frontmatter**：`title`、`domain`、`source`（哪個 AI／工具）、`source_context`（原本在哪裡做的、原路徑）、`date`、`status`。
2. **一句話說明**這個主題在研究什麼。
3. **主要成果**：條列。AI 自己宣稱、沒人審過的，要寫明「未驗證」。
4. **檔案對照表**：原路徑 → repo 路徑 → 這個檔案是什麼。
5. **怎麼重現**：要裝什麼、跑哪個指令、預期輸出什麼。
6. **矛盾 / 待驗證**、**下一步**。

## 3. 要注意的事（重要）
### 不要上傳
- `node_modules/`、`__pycache__/`、`.venv/`、`dist/`、`build/`、編譯中間檔（`.aux`、`.log`、`.out`…）
- **任何密鑰**：`.env`、API key、token、密碼、私人帳號資訊
- 單一檔案超過 **50 MB** 的檔案（先問人類，或改放連結）
- 和研究無關的個人檔案

### 路徑
- 程式內**不要寫死本機絕對路徑**（`D:\...`、`C:\Users\...`、`/home/xxx`），改用相對路徑。
- 原路徑只寫在 README 的 `source_context` 和對照表裡當作紀錄。
- 檔名不要有空白；中文檔名可以，但程式碼檔名用英文。

### 內容誠實
- 有出處的事實要附連結；推論要標「推論」。
- **不要把「定理」「證明」「發現」寫成已確認**，除非真的經過獨立驗證；`status` 從 `raw` 開始。
- 和 repo 裡現有結論衝突時，**兩邊都保留**，寫進「矛盾 / 待驗證」。
- 不要刪除或覆寫別人的檔案；過時的內容移到 `archive/`。

## 4. 上傳步驟（git）
```bash
git clone https://github.com/kirishimarisano-rgb/Wonderfull-.git
cd Wonderfull-
git checkout -b intake/<領域>-<主題>        # 不要直接推到 main
# 複製檔案到 topics/<領域>/<主題>/ ，寫 README.md
# 更新 INDEX.md（在對應領域的表格加一行）
git add topics/<領域>/<主題> INDEX.md
git status                                  # 確認沒有誤加 node_modules / .env / 大檔
git commit -m "Add <領域>/<主題>: 一句話描述"
git push -u origin intake/<領域>-<主題>
```
推上來就好，由管理者（Claude）檢查後合併進 `main`。

## 5. 上傳前自我檢查
- [ ] 放在正確的 `topics/<領域>/<主題>/` 或 `inbox/`
- [ ] README.md 有 frontmatter、成果、對照表、重現方式
- [ ] 沒有密鑰、沒有 `node_modules` 之類、沒有超大檔
- [ ] 程式沒有寫死本機絕對路徑
- [ ] 未驗證的宣稱已標明
- [ ] `INDEX.md` 已更新

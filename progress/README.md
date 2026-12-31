# XYin research and ForMathlib migration workspace

A local, configuration-driven workspace for Lean source files and existing task records. It **does not move or modify Lean files, or run Lean / Lake builds**. It has no network dependencies or third-party frontend packages.

## ForMathlib declaration ledger

[forMathlib-review.tsv](forMathlib-review.tsv) covers stages 1–5. The Evidence view
counts current declarations, retired names and historical assessments separately.
One historical assessment can refer to a declaration that has since been removed.

The `补评` columns record follow-up assessments against a specific revision. The
Evidence view counts a follow-up once it has both a completed review and a verdict.
It counts retired names, retained names, generalisations and reuse of existing
results separately. Use `处理状态` and `说明` for the decision and clear `建议下一步`
when the action is complete. Keep the original verdict even when a more general
result now subsumes the proposed change.
The `补评报告` paths refer to local run reports and are relative to the ledger.

| ID | Meaning |
| --- | --- |
| 001–319 | Independent assessments of the original declarations at `0ed6363` |
| P01–P04 | Earlier independent assessments carried over unchanged |
| H01–H29 | Private helpers recorded for context |
| N… | Declarations added to the inventory later, including helpers and moves from PhD |

Keep IDs, original assessments and original paths stable. Use the batch column for
A (Laurent expansions), B (coefficient lifts), C (j and elliptic points) or D (period
lattices and Weierstrass functions). A blank batch records work outside these four
groups. For a retired name, clear the current file and record its replacement.
Give each new declaration its own row, with the full Lean name and current file.
When a module enters the inventory, include its existing declarations as well.
For example, N090 records the earlier no-limit lemma in `Analysis/Complex/Periodic`.
A new or generalised theorem needs a separate assessment before submission.

After updating the Lean files and the ledger, run `lake --wfail build XYin.ForMathlib`
and then `python3 -B progress/check_review.py` from the repository root. The checker
compares source declarations in the listed modules with Lean's compiled environment.
It ignores local notation and generated proof terms. Refreshing the Dashboard only
reads the ledger and does not invoke Lean.
If a replacement is later retired, update earlier rows pointing to it. The checker
flags exact references to retired names in the destination column.

After building `XYin.PhD.Cox.Theorem11_1.Main`, use
`python3 -B progress/check_review.py --refresh-cox` to update the `Cox 11.1` column.
The markers `i` and `ii` follow local declarations in the types and bodies of the
compiled proofs. An import alone does not count as use.
The dash marks a current declaration absent from both proofs. Retired names have
`不适用` in this column.

## Open the workspace

From the repository root, run the local server with Python 3.10 or later:

```sh
python3 -B progress/server.py
```

Then open <http://127.0.0.1:8765>. The server listens only on your machine and supports saving configuration to the repository and refreshing the scan. Press Ctrl+C to stop it. If the port is in use, add `--port 8766`.

You can also double-click `index.html` to browse and edit offline. Offline changes are retained as drafts in the current browser. Export the configuration to JSON to keep a copy, then use Import to load it. **Exporting does not write back to the repository.** Browser storage is separate for different browsers and addresses; export important changes or save them through the local server.

To use an exported file as the repository configuration, replace `config.json` in this directory with it, then regenerate:

```sh
python3 -B progress/generate.py
```

This refreshes `snapshot.json` and the self-contained `index.html`. While the server is running, you can also refresh the scan from the interface.

## Current project layout

- **PhD → Cox → Theorem 11.1** groups integrality, orders, class field theory,
  Chebotarev and ring class fields. The main proof uses singular moduli. The alternative
  nonsquare-norm argument is in `Integrality.lean`.
- **ForMathlib → Geometry → Meromorphy on manifolds** contains the shared chart
  predicates `MMeromorphic` and `MMeromorphicNF`, their arithmetic, order, composition
  and normalisation. **ForMathlib → Analysis → Meromorphic functions** contains the
  one-variable results, the codiscrete germ field and their upper half-plane specialisations.
- **ForMathlib → NumberTheory → Modular functions** contains `ModularFunction`, the
  field operations, slash action, cusp-growth criteria and congruence subgroup API.
  The [level-one modular function j](../XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/ModularFunction.lean)
  lives under **NumberTheory → j-function**.
- **PhD → Foundation → Meromorphy** groups divisors, the alternative germ field,
  local analytic fractions, the sheaf construction and their comparisons.
  The local-fraction comparison concerns raw scalar meromorphy on complex curves.
  **Modular functions** compares the shared bundle with the bundled-class experiment
  and retains explicit cusp coordinates. **j-function** covers explicit coefficients
  and level transforms.
- **PhD → Modular curves** contains level-one geometry, the projective line, the plane
  model and the separately pinned AINTLIB sources. The [build guide](../README.md#build)
  explains the independent targets.

Historical Cox tickets use the original flat filenames. The scanner links their scope
to the current modules without editing the board or treating a past ticket as a new proof check.

## Repository map

Choose **Repository map** in the sidebar, or open `index.html#map`, to explore the repository as a 2.5D archipelago. Mathlib is the large central main island. ForMathlib projects are harbours with quays, warehouses and piers attached to Mathlib by solid causeways. Research projects remain independent islands across the water. Harbour structures, natural shorelines and labels distinguish the layers as well as colour. Solid foundations express the shared-library organisation; white dashed routes alone represent actual imports. The pale sea and white cloud boundary are visual aids, not proof or migration status.

The map page opens directly onto the map controls, without the global breadcrumb/configuration toolbar or introductory banner. Scan, import, export and save controls remain on the other workspace pages; the sidebar, map navigation and any state notices remain available. On desktop windows, the main and project maps use the viewport space left by their own controls, warnings and footer instead of a fixed minimum-height board. The full map fits at its initial zoom; zooming, dragging and **Expand map** remain available for inspecting detail. The camera and cloud field retain their positions when the window is resized. A small minimum board height preserves usable controls if unusually large notices or a short window leave too little room.

The outer white fog fills the whole map frame, including its corners and side margins. Broad cloud sheets and smaller wisps vary in size, outline, orientation and density. Selected banks have clearer edges, partial highlights and pale blue-grey shading, while the surrounding haze stays soft. Their seeded arrangement stays consistent across refreshes; two layers drift gently on different slow cycles. The fog sits behind the protected coastal sea, routes, islands and warning symbols, so it cannot conceal those elements or intercept clicks. The sea boundary follows the islands during zooming and panning, while fog continues to fill the frame. Fog motion is disabled when the system requests reduced motion.

The cloud artwork uses three cached source images: the base haze and two drifting sheets. The cloud field uses the same camera as the sea and islands, so dragging and zooming move them together. Only the visible cloud area is copied into three display canvases when the camera or window size changes; neighbouring image tiles are reflected to continue the field beyond its original edges. Idle animation changes only the two drifting layers' position and opacity. Extra margin covers the slow drift.

On touch devices, or when the page first opens at 700 CSS pixels wide or narrower, the map loads three embedded, pre-rendered 864 × 564 PNGs sequentially. It reuses these decoded images between maps without creating source canvases or running SVG blur and noise filters. Display buffers are capped at one pixel per CSS pixel and three million pixels in total, including drift margins. This limits the cloud source and display pixel storage to roughly 18 MB, excluding browser overhead, and avoids the large filter-rendering memory peak on phones. A lightweight CSS haze remains if decoding fails. Desktop views retain the original SVG rasterisation and a source cache that can upgrade to a bounded 2× density; each desktop display buffer is limited to four million pixels. Both paths work in the standalone offline HTML, with the same slow drift and reduced-motion support.

The baked images in `web/fog-assets.js` come from the same seeded `fogArtwork` used on desktop. After changing that artwork, regenerate the images with `node progress/bake_fog.cjs /path/to/node_modules/@resvg/resvg-js`, then regenerate the HTML. The renderer is only a developer tool; no npm package or external image is required to view the dashboard. Asset tests check complete PNG data and detect stale artwork.

Two faint islands in the main map's outer cloud layer mark **Monstrous moonshine** and **Cox 11.1(ii)** as planned destinations. Click either island, or use Enter or Space when focused, to open its parchment sea chart. The whole chart uses aged parchment, warm ochre shading and sepia ink. Three separate islands sit among coastal shallows and ink-drawn waves, with a compass rose and a sailing boat. Numbered ruins, a tower and a treasure chest mark the reading ports. Sepia dashed shipping routes cross the water and disappear at the shores; each port has a short title and reference.

The parchment emerges from a generous, slowly drifting cloud rim, using the same cached cloud field around and through its edges. Unequal shallow pockets fade the decorative paper skin, backing and shadow together, so exposed torn edges alternate with dense cloud and translucent haze. The static alpha masks intersect; the central paper remains opaque. There are no separate cloud sprites or extra cloud animations. The rim and fade depths are narrower on small screens to preserve reading space, with text sizes unchanged. All text, routes, controls and floating notes sit outside the masked layer and remain clear and interactive. Fine paper fibres, faded stains and faint folds are static background details; the embedded texture needs no live noise filter or external asset. Reduced-motion preferences stop the shared cloud field's drift.

Click a port to open **Field notes** as a non-modal floating panel inside the chart. Opening, switching and closing notes do not scroll the page or map. The panel uses the visible part of the chart and prioritises space clear of the selected port; it adapts when the window or paper scrolls. Its body scrolls independently while the close button stays visible. Notes contain the complete citation, original literature links and existing repository material. Selecting another port replaces the notes; selecting the same one, choosing **Close field notes** or pressing **Escape** closes them and returns focus without scrolling. Escape closes notes before exiting an expanded map.

Wide desktop windows also fit the complete parchment chart into the available height. Spacing is tightened and the three ports retain their text sizes. The goal formula remains at the top; its longer explanation is available under **About this chart**. Shorter laptop windows use slightly smaller landmark illustrations without shrinking the labels. Notes remain inside the visible paper in both normal and expanded modes. Narrow or very short windows retain the readable scrolling arrangement, and opening longer chart notes can scroll the paper independently.

Moonshine follows Conway–Norton, Frenkel–Lepowsky–Meurman and Borcherds; Cox follows the orders, modular equations and ring class field argument for Theorem 11.1(ii). Moonshine's first landmark also contains the repository provisions. Each Cox landmark includes the source book and its pagination note without guessing an edition. **About this chart** retains the planning context, including the existing `theorem_11_1_ii` declaration without assessing build status. Narrow charts rearrange the landmarks and route together while keeping the labels at a readable size.

The dotted sea route is a suggested reading order, distinct from the main map's actual import routes. **Back** and **Main map** sit in the common navigation position at the top left of the outer map frame; **Expand map** sits at the top right. These controls remain outside the scrolling parchment. References remain scrollable in expanded and narrow views. Repository buttons open the existing file details and identify ForMathlib or research material. A source absent from the current scan is labelled instead of becoming a dead button. External references open separately and require an internet connection; the chart itself is embedded in the offline HTML. Names and references live in `plannedCharts`, with responsive port positions and routes in `treasureLayouts` in `web/map.js`. These landmarks do not enter the scanned dependency graph, change manual configuration or infer progress from the scan.

Islands aggregate top-level projects and their subprojects using the current matching rules and individual overrides. Names and descriptions follow your configuration. Physical file location determines the inner or outer ring: files under `XYin/ForMathlib/` stay in the library layer even if manually assigned to a research project. Such differences are explained in the island details. Uncategorised files and empty configured projects remain visible.

Hover or focus a harbour or island to reveal its direct dependencies and consumers as white dashed shipping routes. Arrows point **from the importing project to its dependency**. Click a project harbour or island to enter its internal map. Subprojects open the next level; file markers open the existing file details. **Back** and **Main map** use the same top-left position in the outer map frame across the main view, projects, approaches and treasure charts, in both normal and expanded modes. The first control row reserves their space, so titles and warnings cannot move or cover them; zooming, panning and parchment scrolling are independent. The main view's layer key sits beside the warning legend below the sea. Back retraces map navigation; Main map returns directly to the repository view and clears the navigation history. The breadcrumb trail also links to ancestor projects. Project details retain an explicit link to the ordinary catalogue.

Internal maps follow the configured hierarchy, including files assigned directly to a parent alongside its subprojects. Their compact header combines the project name, breadcrumb, layer label and warnings; pagination shares the status row below the map so entering a project leaves most of the canvas height available. **Project details** retains the description and full import information. **Approach** appears only for two or more explicitly configured routes to the same comparison target, with the target identified. A single implementation, support record or legacy label does not introduce another map layer. Search and pagination keep large file collections readable while retaining access to every file, and path hints distinguish repeated filenames. These are view controls and do not change assignments or configuration.

A **yellow triangle with an exclamation mark** identifies a project containing multiple approaches to the same goal, including within its subprojects. The warning follows every ancestor up to the main map. A **red octagon with a cross** identifies ForMathlib imports outside Mathlib and ForMathlib; these warnings also roll up through the owning hierarchy. Both symbols can appear together. A legend explains the symbols, and current-project warning buttons remain visible when entries are filtered or paged. Open the warning details to see each affected goal and its routes, or the offending file, import and source line. Warning details link directly to the affected project or file. A single Approach is not itself marked as a competing-project warning. These are review prompts, not a build result or a change to migration records.

Routes at each level are projected from the same resolved direct import evidence. References entering or leaving the current project are marked as outside the current map; imports within a single aggregated subproject remain available in its details. Only routes with visible endpoints are drawn, while the details retain the full dependency evidence. No navigation step invents dependencies or treats mathematical relationships as imports. Mathlib and the external beacon retain their dependency details rather than claiming a scan of their own internal source trees.

Mathlib is represented by the modules imported by this repository; its own source and internal dependencies are not scanned. **External dependencies** is a fog-edge beacon, separate from the project islands. It contains exact modules identified from installed toolchain/package sources or recorded environment evidence. Details distinguish **Installed source** from a **Historical build record**; neither certifies a current build. External facts are refreshed with each scan and saved in the offline HTML.

The separate AINTLIB bridge environment has an explicit local mapping: imports such as `AINTLIBDrafts.DVRPlace` from direct files in `XYin/PhD/ModularCurves/ModularPolynomialCurve/AINTLIBDrafts/` resolve to the retained source in that directory. This follows `RunAINTLIBBridge.py`; it does not rename files, change imports, or make the separate environments interchangeable. These references appear among the island's internal imports, with links to both local files. Exact `ModularCurves.*` external modules are recognised using source hashes from the successful historical bridge receipt, provided its pinned revisions and toolchain still match the bridge script.

**Unresolved imports** lists references without a matching local file or applicable external evidence, separately from the beacon. The global list and each affected island show the source file, line, imported module and reason. Missing source inventories or historical evidence can leave a valid import unresolved; this list is not an exhaustive build check, and Mathlib's internal modules are not validated. ForMathlib boundary violations retain their warning status independently of resolution.

Use **Expand map** for more room, especially in a narrow window; **Escape** exits the expanded view. The island selector brings its chosen island into view. The map is embedded in the standalone HTML and works offline. **Refresh scan** updates its data alongside the other pages, retaining configuration drafts. Map selection, zoom and panning do not alter the saved configuration or any Lean files.

## Shared library and research workspace

**ForMathlib** is presented as the shared library, with its own navigation area and overview shelf. **Research workspace** contains PhD, NFIL, Others and any additional categories. The overview describes the intended workflow: develop within research projects, consolidate reusable results into ForMathlib, and reuse the library from research projects. This is a workspace organisation, not a claim that migration or adoption is complete.

Project pages and cards retain their library or research context. **Project relationships** show each endpoint with an explicit area label, its category and project path, and a distinct background. The original direction, relationship type and notes remain unchanged. The distinction follows the existing `formathlib` category ID, so renaming its display label preserves its library role; other categories remain in the research workspace. No configuration migration or source-file movement is involved.

Ordinary pages expose project, relationship and relevant Approach operations. Raw code-record creation is available under a project's collapsed **Advanced settings**. Category maintenance, stored code records, environments and matching rules remain available in **Configuration → Advanced settings**.

## Projects, approaches and supporting code

A **project** describes a mathematical topic or piece of work. Subprojects divide that topic: for example, ForMathlib → NumberTheory contains q-expansion, Laurent q-expansion and j-function. File counts include child projects.

An **approach** is an implementation route towards an explicit **comparison target**. The dashboard shows and counts approaches only when at least two routes belong to that same target. Routes belonging to different targets are never pooled into a comparison. Empty targets and targets with a single route keep their recorded scope without an Approach heading or count. For example, the two Cox routes are compared for Theorem 11.1(i), not for every result in the chapter. Current, Alternative and Reference describe a compared route's intended role, not a verified proof status.

When a project owns a single implementation, the project represents it. Cards and project details show one project name and one introduction, with purpose and environment as project properties. The introduction uses the project description, falling back to the implementation description when the project description is blank. The project editor also exposes the environment and build entry modules. Existing implementation names and notes remain in the configuration and are available in the editor and **Configuration → Advanced settings**; they are not repeated as a second title and introduction on the project page. **View files** on a project card opens all its files, including files assigned to the project without a separate code record. Other ordinary implementation records can have one of these purposes:

- **Project implementation**: the implementation of a project or subproject, without implying competing routes.
- **Shared library code**: reusable library material. This does not certify downstream adoption or a successful build.
- **Common support**: code supporting other work.
- **Comparison and integration**: bridges or comparisons between implementations.

Ordinary projects do not show a zero-approach count or ask you to create an approach unnecessarily. Representing a single implementation as its project is a presentation choice; it does not change configuration, file assignments or implementation relationships. Complementary work, such as the plane model and the actual AINTLIB modular curve, appears as separate subprojects. Their recorded relationship and independent environments remain available.

Use **Configuration → Comparison targets** to define a goal and its scope. Implementation records can then be assigned as routes to that target. Other purposes do not require a comparison target. Labels, descriptions and assignments remain editable. Relationships use project names, with category and ancestor context to distinguish similar names. When a project contains multiple records, the endpoint also identifies the particular route or code record. The saved relationship endpoints and notes are retained. Relationships can connect any implementation or support records; they are not restricted to competing approaches.

Older exported configurations and retained browser drafts are still accepted. Records without a purpose are displayed as neutral project implementations. Importing an older configuration does not infer new mathematical targets or discard its notes.

The one-time structure migration is implemented in `migrate_structure.py`. It previews changes by default (`--check`) and writes only with `--apply`. Before saving, it keeps the exact original configuration in `backups/config-before-structure-v2-<hash>.json`. Existing record IDs, names, descriptions, environments, build entries and relationship notes are retained. Manual overrides keep their selected record; their owning project follows that record if it becomes part of a subproject. Only three recognised, unchanged default rules are refined to separate broad NumberTheory content, sheaf comparisons and the two parts of Cox's theorem. Customised rules are retained and reported for review. The migration runs once and is not repeated by Refresh scan.

## Discover new ForMathlib directories

**Refresh scan** and `generate.py` detect new immediate subdirectories of `XYin/ForMathlib/`, including empty directories. For example, a new `Topology/` directory receives a **ForMathlib → Topology** project and a rule matching `XYin/ForMathlib/Topology/**/*.lean`. New defaults are saved to `config.json` and included in the regenerated HTML. No Lean files or imports change.

Existing directory-wide rules are retained. When a rule is needed, discovery reuses an unambiguous matching top-level project or creates one with the directory's name. It does not create an approach or infer a proof status. New rules sit above the built-in catch-all rules in priority, but below existing manual rules and individual overrides. Existing names, descriptions, project relationships, approaches, migration records and rule order are preserved.

Each directory is recorded as already considered. Later scans do not undo your edits, restore deleted projects or rules, or remove entries when a directory disappears. Hidden directories and symbolic links are ignored. Unsupported directory names, ambiguous existing projects or a missing ForMathlib category are reported without guessing a replacement.

Unsaved interface edits are retained when new defaults arrive, including edits made while a scan is running. A matching project you have just created in the draft is reused instead of being duplicated. Undo still reverses your edits without removing defaults already saved by the scan. If older undo steps would remove a project now required by discovered rules, those steps are cleared with a notice; recent compatible steps remain available. If another window has changed the saved configuration, the scan reports a conflict and retains your draft. Save your own edits with **Save to repository** when ready.

After updating the dashboard's Python or JavaScript sources, restart an already-running local server and reload the page to use the new behaviour. Starting the server or merely opening a page does not add configuration entries; discovery runs on **Refresh scan** or when you run `generate.py`.

## ForMathlib import checks

Every source scan, including **Refresh scan**, checks explicit imports in `XYin/ForMathlib.lean` and files under `XYin/ForMathlib/`. Imports must refer to Mathlib or the repository's ForMathlib modules. Other explicit imports produce a red **ForMathlib import warning** on the owning project or subproject page, with the file path, imported module and source line. Parent pages include their subprojects' warnings, and affected project cards are marked in red. Ownership follows the current matching rules and manual overrides; no configuration is rewritten for this check. The ForMathlib category page also includes offending files that have not been assigned to a project.

Select an offending file to inspect its details. Correct the import in your editor, then use **Refresh scan** again to clear resolved warnings. A checked page without violations shows **No external imports found**; older snapshots without check results do not claim a pass. Results are stored in the generated snapshot and remain visible offline. This check does not run Lean, certify a build or inspect Mathlib's own dependency packages.

## Available in the first version

- Browse ForMathlib, PhD, NFIL and Others in the sidebar. PhD contains logical projects such as Foundation, Cox and Modular curves. NFIL is initially empty.
- Add, edit and delete categories, projects, comparison targets, implementation records and environments in configuration management. Reassign dependent entries before deleting an item; deleting configuration never deletes source files.
- Search project files, filter by implementation record, inspect imports and direct consumers, and select several files to change their project or implementation assignments together.
- Edit project relationships: complementary, alternative, mirror, generalisation, specialisation, equivalence within a stated scope, partial integration or unconfirmed. Alternative relationships outside a shared comparison target are flagged for review rather than silently reclassified.
- Create ForMathlib migration items with sources, targets, stages and the downstream projects in scope. Record manual adoption confirmation separately.
- Read the adoption matrix by **Migration task** (rows) and **Project** (columns). Every project outside the shared-library category is checked, including parent projects and subprojects; parent columns include their descendants. ForMathlib projects supply the shared implementations and are omitted from the columns, while their configuration and implementation file links are retained. This distinction uses the stable `formathlib` category ID, so manually renaming the category does not change it. Green cells mean **ForMathlib only**, blue **Outside ForMathlib only**, yellow **Both**, and **—** means no imports detected. Colours reflect direct and indirect imports of each task’s recorded implementation files, grouped by their actual location under `XYin/ForMathlib/` or outside it. No counts are shown. Manual consumer selections and confirmations are retained in the configuration but do not limit which projects are checked or determine their colours. Expand **View implementation files** and select a scanned path to inspect its details and imports; absent paths remain visible as **Not in current scan**. Import status and manual confirmation do not certify a successful build.
- View historical evidence and detailed Cox ticket records, including dates, scope and AINTLIB source matches.
- Undo draft edits, import and export configuration, save locally, and detect conflicting saves from different windows. Earlier drafts and drafts from other windows are retained separately and can be viewed, exported, loaded or deleted. Deletion is rejected if another window has updated the retained draft.

## Configuration is the editable source of truth

`config.json` uses `schemaVersion: 1`:

| Field | Contents |
| --- | --- |
| `categories` | Repository categories |
| `projects` | Projects and their parents; parent and child belong to the same category |
| `targets` | Optional comparison targets, with owning projects and explicit mathematical scope |
| `approaches` | Implementation records; the legacy key is retained for compatibility. Optional `kind` distinguishes approaches, project implementations, library code, support and bridges; genuine approaches require a `targetId` |
| `environments` | Toolchains and notes about separate environments |
| `assignments` | File path rules; the last matching rule wins |
| `overrides` | Manual file assignments, taking precedence over every rule |
| `relations` | Manually recorded relationships between implementation records and their scope; stable endpoint IDs are retained |
| `migrations` | Migration items, source and target files, stages, intended consumers and manual adoption confirmation |
| `discoveredForMathlibDirectories` | Optional list of directories already considered by discovery; retained so later scans respect manual edits and deletions |
| `structureVersion` | Optional marker for the one-time topic/approach separation; normal scans do not repeat this migration |

Paths are relative to the repository root and use `/`. `*` matches within one path component, `**` matches across components, and `**/` can match zero components. Editing rules does not reorganise Lean files. Moving an approach to another logical project also updates the rules and individual file assignments that reference it. IDs remain stable; display names can change.

`candidate → preparing → ready → switching → complete` describes manually recorded migration stages only. Source files can remain as independent approaches. Targets must be under `XYin/ForMathlib/` and may name planned files that do not yet exist. Saving does not modify imports.

The local service accepts configuration JSON only from its own page. It uses a hash of the configuration file to prevent an older page from overwriting another page's save. If a conflict occurs, export the local draft, load the repository configuration and reconcile the changes. There is no interface for executing arbitrary commands or writing arbitrary files.

## Evidence and scope

The scanner covers `XYin/`, `XYinTest/` and the two root Lean entry points, excluding dependency directories. Source hashes and imports are static observations, not proof-completion claims. The adoption matrix counts files that import source or target modules directly or indirectly, excluding the migration's source and target files themselves. The absence of detected references does not establish the absence of a mathematical dependency.

- Cox ticket status comes from each file's `Status` entries and `tickets.json`, and includes proof and cleanup tasks. Old proof skeletons retained in the documentation are not counted as gaps in the current source.
- The ForMathlib overview is a historical report with a fixed date and scope. Newly migrated modules do not inherit its verification status.
- AINTLIB records come from a separate pinned environment. Matching source files do not replace rechecking the dependency environment and transitive axioms.
- `.mathlib-quality/` is ignored by the repository. If it is unavailable on another machine, the dashboard reports this and retains the other data.

## Files and checks

The interface sources are `web/template.html`, `web/style.css`, `web/model.js` and `web/app.js`. Do not edit the generated `index.html` directly. `generate.py` and `server.py` use only the Python standard library. Generated files remain in the repository so they can be opened directly. They contain the current machine's repository path and are not uploaded automatically.

```sh
python3 -B progress/generate.py
node --test progress/test_model.cjs progress/test_app.cjs progress/test_map_model.cjs progress/test_map_camera.cjs progress/test_map_notes.cjs
python3 -B -m unittest discover -s progress -p 'test_*.py'
```

The Python tests use temporary directories. HTTP tests require a local loopback port. They do not run Lean or change the repository configuration or proof files.

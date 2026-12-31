-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/pruebasjoao/test/refs/heads/main/JmodsLibV1.0 at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/aaaaa/refs/heads/main/Prueba at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Main%20segunda%20parte at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Jugadores at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Script%20y%20de%20juegos at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Animaciones at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Mouse%20Aimbot at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Aimbot%20Antiguo at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/aimnpc at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Hop at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/telekinesis at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/TPSYSTEM at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/condonxdd at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/creditos at run time	
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Remote at run time 
-- [ LeakD ] loader: this script fetches https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Notificaciones at run time	
local module, Window, UserInputService, LocalPlayer2, Humanoid, num2, num3, flag4, flag5, flag6, 
	func10	
	
do 
	module = loadstring( 
		game:HttpGet( 
			"https://raw.githubusercontent.com/pruebasjoao/test/refs/heads/main/JmodsLibV1.0" 
		)	
	)() 
	_G.Rayfield = module	
	
	local tbl = { 
		Name = "Jmods Universal",	
		Icon = tonumber("127271155083726"), 
		LoadingTitle = "Subscribete: joao_mods",	
		LoadingSubtitle = "Cargando Jmods universal....",	
		Intro = false, 
		AnimationIntro = 5,	
		OpenButtomImage = tonumber("91756317750919"), 
		DragImage = tonumber("127271155083726"), 
		Theme = "Oscuro", 
		HideCloseButton = true	
	} 
 
	Window = module:CreateWindow(tbl) 
	task.delay(	
		0.3, 
		function() 
			pcall(function()	
				local tbl = {}	
				local HttpService = game:GetService("HttpService") 
				local CoreGui = game:GetService("CoreGui") 
				local gameRef = game 
				local LocalPlayer = gameRef.Players.LocalPlayer	
				local JobId = gameRef.JobId	
				local v1 = (function() 
					if gethwid then 
						return tostring(gethwid())	
					end 
	
					if getdeviceid then 
						return tostring(getdeviceid())	
					end	
 
					if identifyexecutor then 
						local v1, v2 = identifyexecutor() 
						return "exec_" .. tostring(v1) .. "_" .. tostring(v2 or "0") 
					end	
 
					return "unknown_" .. tostring(LocalPlayer.UserId)	
				end)()	
 
				if tbl[v1] then	
					for _, child in ipairs(CoreGui:GetChildren()) do 
						if child:IsA("ScreenGui") or child:IsA("Frame") then	
							pcall(function()	
								child:Destroy() 
							end)	
						end 
					end 
					return 
				end	
 
				local str = "Desconocido" 
				local str1 = "Desconocido" 
				local pcallRef = pcall	
				pcallRef(function() 
					str = game:GetService("MarketplaceService"):GetProductInfo(game.PlaceId).Name 
				end)	
				pcallRef(function()	
					if identifyexecutor then 
						local v1, v2 = identifyexecutor() 
						str1 = tostring(v1) .. " v" .. tostring(v2 or "?") 
					elseif getexecutorname then	
						str1 = tostring(getexecutorname())	
					end 
				end) 
				local v2 =	
					"roblox://experiences/start?placeId=" 
						.. game.PlaceId .. "&gameInstanceId=" .. JobId	
				local v3 = "https://www.roblox.com/games/" .. game.PlaceId 
	
				local tbl1 = {	
					AF = "Afganistán", 
					AL = "Albania", 
					DZ = "Argelia", 
					AR = "Argentina", 
					AM = "Armenia",	
					AU = "Australia", 
					AT = "Austria",	
					AZ = "Azerbaiyán",	
					BD = "Bangladés", 
					BE = "Bélgica",	
					BO = "Bolivia", 
					BR = "Brasil",	
					BG = "Bulgaria",	
					CA = "Canadá", 
					CL = "Chile",	
					CN = "China", 
					CO = "Colombia", 
					CR = "Costa Rica", 
					HR = "Croacia",	
					CU = "Cuba", 
					CZ = "Chequia", 
					DK = "Dinamarca", 
					DO = "Rep. Dominicana",	
					EC = "Ecuador", 
					EG = "Egipto", 
					SV = "El Salvador",	
					EE = "Estonia",	
					FI = "Finlandia", 
					FR = "Francia", 
					GE = "Georgia", 
					DE = "Alemania",	
					GR = "Grecia",	
					GT = "Guatemala", 
					HN = "Honduras", 
					HU = "Hungría",	
					IS = "Islandia", 
					IN = "India",	
					ID = "Indonesia", 
					IR = "Irán",	
					IE = "Irlanda",	
					IL = "Israel", 
					IT = "Italia", 
					JP = "Japón", 
					KZ = "Kazajistán", 
					KR = "Corea del Sur",	
					MX = "México", 
					MD = "Moldavia",	
					MA = "Marruecos",	
					NL = "Países Bajos", 
					NZ = "Nueva Zelanda",	
					NI = "Nicaragua", 
					NG = "Nigeria",	
					NO = "Noruega",	
					PA = "Panamá", 
					PY = "Paraguay",	
					PE = "Perú", 
					PH = "Filipinas", 
					PL = "Polonia", 
					PT = "Portugal",	
					RO = "Rumanía", 
					RU = "Rusia", 
					SA = "Arabia Saudita", 
					RS = "Serbia",	
					SG = "Singapur", 
					SK = "Eslovaquia", 
					SI = "Eslovenia",	
					ZA = "Sudáfrica",	
					ES = "España", 
					SE = "Suecia", 
					CH = "Suiza", 
					TH = "Tailandia",	
					TR = "Turquía",	
					UA = "Ucrania", 
					AE = "Emiratos Árabes", 
					GB = "Reino Unido",	
					US = "Estados Unidos", 
					UY = "Uruguay",	
					VE = "Venezuela", 
					VN = "Vietnam"	
				}	
 
				local str2 = "Desconocido" 
				local str3 = "Desconocido" 
				local v4 = syn and syn.request or http_request or request or http and http.request 
	
				if v4 then 
					local ok, result = pcall(function()	
						return v4({Url = "https://ipinfo.io/json", Method = "GET"})	
					end) 
					if ok and result and result.StatusCode == 200 then	
						local ok1, result1 = pcall(HttpService.JSONDecode, HttpService, result.Body) 
						if ok1 and result1 then	
							local v5 = result1.country or "??"	
							local v6 = tbl1[v5] and tbl1[v5] .. " (" .. v5 .. ")" 
							local region = result1.region	
							str2 = v6 or v5 
							str3 = region or "Desconocido" 
						end 
					end	
				end 
 
				if CoreGui:FindFirstChild("Jmods_NotifyFlag") then 
					return	
				end 
 
				local jmods_NotifyFlag = Instance.new("Folder")	
				jmods_NotifyFlag.Name = "Jmods_NotifyFlag"	
				jmods_NotifyFlag.Parent = CoreGui 
				local v7 = game:GetService("UserInputService").TouchEnabled and "📱 Móvil" or "🖥️ PC" 
 
				local function func(arg1)	
					local tbl = {}	
					table.insert( 
						tbl, 
						{	
							name = "👤 Usuario", 
							value = "**"	
								.. LocalPlayer.Name 
									.. "** (@"	
										.. LocalPlayer.DisplayName	
											.. ")" .. "\n🆔 UserId: `" .. LocalPlayer.UserId .. "`", 
							inline = false 
						} 
					) 
	
					if arg1 == "GENERAL" then 
						table.insert(	
							tbl,	
							{name = "🔑 HWID", value = "```" .. v1 .. "```", inline = false} 
						)	
					end 
	
					local v4 = str	
 
					if arg1 ~= "ADMIN" then	
						v4 = 
							v4 
								.. "\n🌐 [Ver en web](" 
									.. v3 .. ")" .. "\n🔗 Unirse:\n```" .. v2 .. "```"	
					end 
 
					table.insert(tbl, {name = "🎮 Juego", value = v4, inline = false}) 
					table.insert(tbl, {name = "🧠 Ejecutador", value = str1, inline = true})	
					table.insert(tbl, {name = "📱 Plataforma", value = v7, inline = true}) 
					table.insert( 
						tbl,	
						{	
							name = "👥 Jugadores", 
							value = tostring(#game.Players:GetPlayers()), 
							inline = true 
						}	
					)	
 
					if arg1 == "GENERAL" then 
						table.insert(	
							tbl, 
							{	
								name = "🌍 Ubicación", 
								value = "País: " .. str2 .. "\nRegión: " .. str3,	
								inline = true	
							} 
						) 
					end 
 
					table.insert(	
						tbl, 
						{name = "🕒 Hora", value = os.date("%Y-%m-%d %H:%M:%S"), inline = false}	
					)	
					return 
						{	
							title = "Jmods Universal • " .. arg1, 
							color = arg1 == "OWNER" and 16766720	
								or arg1 == "ADMIN" and 43775	
								or 16761035, 
							thumbnail = {	
								url = "https://www.roblox.com/asset-thumbnail/image?assetId=" 
									.. game.PlaceId .. "&width=420&height=420&format=png" 
							}, 
							fields = tbl,	
							footer = {text = "Jmods Universal • Whitelist System"}, 
							timestamp = os.date("!%Y-%m-%dT%H:%M:%SZ") 
						} 
				end	
 
				if not v4 then 
					return	
				end	
 
				local v8 = func("GENERAL") 
				local str4 = 
					"https://discord.com/api/webhooks/1557647538834640927/REDACTED"	
				pcall(function()	
					v4( 
						{ 
							Url = str4,	
							Method = "POST", 
							Headers = {["Content-Type"] = "application/json"},	
							Body = HttpService:JSONEncode({embeds = {v8}}) 
						}	
					)	
				end) 
				local v9 = func("OWNER") 
				local str5 = 
					"https://discord.com/api/webhooks/1511481072452636873/REDACTED" 
				pcall(function()	
					v4( 
						{	
							Url = str5,	
							Method = "POST", 
							Headers = {["Content-Type"] = "application/json"},	
							Body = HttpService:JSONEncode({embeds = {v9}}) 
						}	
					)	
				end) 
				local v10 = func("ADMIN")	
				local str6 = 
					"https://discord.com/api/webhooks/1466877279836831796/REDACTED" 
				pcall(function() 
					v4(	
						{ 
							Url = str6, 
							Method = "POST", 
							Headers = {["Content-Type"] = "application/json"},	
							Body = HttpService:JSONEncode({embeds = {v10}}) 
						} 
					)	
				end)	
			end) 
		end 
	) 
	local env	
	MainTab, env = Window:CreateTab("Principal", nil), _G	
	local mainTab = MainTab 
	env.MainTab = mainTab 
	MainSection = mainTab:CreateSection("Main")	
 
	repeat	
		task.wait() 
	until _G.MainTab	
	
	loadstring( 
		game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/aaaaa/refs/heads/main/Prueba") 
	)() 
	local LocalPlayer = game:GetService("Players").LocalPlayer 
	local num = 16	
	local v3 
	local flag = false	
	local flag1 = false	
	local WalkSpeed 
	
	local function func(walkSpeed) 
		local Character = LocalPlayer.Character	
	
		if not Character then 
			return	
		end 
 
		local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
	
		if not Humanoid then 
			return 
		end 
	
		num = walkSpeed 
 
		if v3 then	
			v3:Disconnect()	
			v3 = nil 
		end 
 
		Humanoid.WalkSpeed = walkSpeed	
	
		if walkSpeed ~= WalkSpeed then 
			v3 = Humanoid:GetPropertyChangedSignal("WalkSpeed") 
				:Connect(function()	
					if Humanoid.WalkSpeed ~= num then 
						Humanoid.WalkSpeed = num	
					end 
				end)	
		end	
	end 
 
	local function func1() 
		if v3 then 
			v3:Disconnect()	
			v3 = nil 
		end	
	
		flag1 = false 
		num = WalkSpeed or 16	
		local Character = LocalPlayer.Character 
	
		if not Character then	
			return 
		end	
 
		local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
 
		if not Humanoid then	
			return 
		end 
 
		Humanoid.WalkSpeed = WalkSpeed or 16	
	end 
 
	LocalPlayer.CharacterAdded:Connect(function(character)	
		local Humanoid = character:WaitForChild("Humanoid", 5)	
 
		if not Humanoid then 
			return 
		end	
	
		task.wait(0.3) 
		WalkSpeed = Humanoid.WalkSpeed 
	
		if flag1 and num ~= WalkSpeed then 
			Humanoid.WalkSpeed = num	
 
			if v3 then	
				v3:Disconnect()	
				v3 = nil 
			end 
 
			v3 = Humanoid:GetPropertyChangedSignal("WalkSpeed") 
				:Connect(function()	
					if Humanoid.WalkSpeed ~= num then 
						Humanoid.WalkSpeed = num	
					end	
				end) 
		end	
	end) 
	
	if LocalPlayer.Character then	
		task.spawn(function() 
			local Humanoid = LocalPlayer.Character:FindFirstChildOfClass("Humanoid")	
			if Humanoid then 
				task.wait(0.3) 
				WalkSpeed = Humanoid.WalkSpeed 
			end	
		end) 
	end 
 
	local Slider1 = MainTab:CreateSlider(	
		{ 
			Name = "Velocidad al correr", 
			Range = {1, 500},	
			Increment = 1,	
			Suffix = "velocidad", 
			CurrentValue = 16, 
			Flag = "sliderws", 
			Callback = function(value)	
				if not flag then	
					flag = true 
					return 
				end	
 
				if value == num then	
					return 
				end	
	
				flag1 = value ~= (WalkSpeed or 16) 
				func(value) 
			end, 
		} 
	)	
	local mainTab1 
	mainTab1, Slider = MainTab, Slider1	
	local gameRef	
	Button_ResetSpeed, gameRef = 
		mainTab1:CreateButton(	
			{ 
				Name = "Restaurar velocidad original",	
				Callback = function()	
					func1() 
				end,	
			} 
		), 
		game 
	local LocalPlayer1 = gameRef:GetService("Players").LocalPlayer	
	local num1 = 50 
	local v4 
	local flag2 = false 
	local flag3 = false	
	local JumpPower 
 
	local function func2(jumpPower)	
		local Character = LocalPlayer1.Character	
 
		if not Character then 
			return 
		end	
	
		local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
 
		if not Humanoid then	
			return 
		end	
 
		num1 = jumpPower	
	
		if v4 then 
			v4:Disconnect() 
			v4 = nil 
		end 
	
		Humanoid.JumpPower = jumpPower 
	
		if jumpPower ~= JumpPower then	
			v4 = Humanoid:GetPropertyChangedSignal("JumpPower") 
				:Connect(function()	
					if Humanoid.JumpPower ~= num1 then 
						Humanoid.JumpPower = num1	
					end	
				end) 
		end	
	end 
 
	local function func3(character) 
		local Humanoid = character:WaitForChild("Humanoid", 5)	
 
		if not Humanoid then 
			return 
		end	
 
		task.wait(0.3) 
		JumpPower = Humanoid.JumpPower	
	
		if flag3 and num1 ~= JumpPower then 
			Humanoid.JumpPower = num1 
 
			if v4 then	
				v4:Disconnect()	
				v4 = nil 
			end 
	
			v4 = Humanoid:GetPropertyChangedSignal("JumpPower") 
				:Connect(function()	
					if Humanoid.JumpPower ~= num1 then 
						Humanoid.JumpPower = num1	
					end	
				end) 
		end 
	end 
 
	local function func4()	
		if v4 then 
			v4:Disconnect()	
			v4 = nil	
		end 
	
		flag3 = false 
		num1 = JumpPower or 50	
		local Character = LocalPlayer1.Character	
 
		if not Character then	
			return 
		end 
 
		local Humanoid = Character:FindFirstChildOfClass("Humanoid")	
 
		if not Humanoid then 
			return 
		end	
 
		Humanoid.JumpPower = JumpPower or 50 
	end	
	
	LocalPlayer1.CharacterAdded:Connect(func3) 
 
	if LocalPlayer1.Character then 
		task.spawn(function()	
			local Humanoid = LocalPlayer1.Character:FindFirstChildOfClass("Humanoid")	
			if Humanoid then 
				task.wait(0.3) 
				JumpPower = Humanoid.JumpPower	
			end 
		end)	
	end 
	
	local Slider2 = MainTab:CreateSlider(	
		{ 
			Name = "Salto", 
			Range = {1, 500}, 
			Increment = 1, 
			Suffix = "Poder",	
			CurrentValue = 50, 
			Flag = "sliderjp",	
			Callback = function(value)	
				if not flag2 then 
					flag2 = true	
					return 
				end	
	
				if value == num1 then 
					return	
				end 
 
				flag3 = value ~= (JumpPower or 50) 
				func2(value)	
			end, 
		} 
	) 
	local mainTab2	
	mainTab2, Slider = MainTab, Slider2 
	local gameRef1 
	Button_ResetJump, gameRef1 =	
		mainTab2:CreateButton(	
			{ 
				Name = "Restaurar salto original", 
				Callback = function() 
					func4()	
				end,	
			} 
		), 
		game	
	local Players = gameRef1:GetService("Players") 
	UserInputService = game:GetService("UserInputService")	
	local RunService = game:GetService("RunService") 
	local CoreGui = game:GetService("CoreGui")	
	LocalPlayer2 = Players.LocalPlayer	
	local v5 
	local HumanoidRootPart 
	num2 = 16 
	num3 = 0.61 
	local tbl1 = {}	
	flag4 = false 
	flag5 = false	
	flag6 = false	
	local Space = Enum.KeyCode.Space 
	local v6	
	local v7 
	local v8	
	local v9	
	local v10 
	local connection	
	local func5 
 
	func5, createJumpButton = 
		function()	
			if v7 then 
				v7:Destroy() 
				v7 = nil 
			end	
			if v6 then 
				v6:Destroy() 
				v6 = nil	
			end	
		end, 
		function() 
			if v7 then 
				v7:Destroy()	
			end	
 
			if not v6 then 
				v6 = Instance.new("ScreenGui")	
				v6.Name = "TouchControls" 
				v6.ResetOnSpawn = false	
 
				if	
					not pcall(function()	
						v6.Parent = gethui and gethui() or CoreGui 
					end) 
				then 
					v6.Parent = LocalPlayer2:WaitForChild("PlayerGui") 
				end	
			end 
	
			v7 = Instance.new("TextButton")	
			local v1 = v7 
			v1.Size = UDim2.new(0, 100, 0, 100)	
			v1.Position = UDim2.new(1, -120, 1, -120) 
			v1.Text = "⭧"	
			v1.TextScaled = true	
			v1.BackgroundColor3 = Color3.new(1, 1, 1) 
			v1.BackgroundTransparency = 0.2	
			v1.Parent = v6 
			local uiCorner = Instance.new("UICorner") 
			uiCorner.CornerRadius = UDim.new(0.2, 0) 
			uiCorner.Parent = v7	
			v7.MouseButton1Down:Connect(function() 
				if flag6 then 
					flag5 = true 
				end	
			end) 
			v7.MouseButton1Up:Connect(function() 
				flag5 = false	
			end)	
		end 
 
	cleanupJumpButton = func5 
	local func6	
	
	func6, connectInputs = 
		function() 
			if v8 then	
				v8:Disconnect() 
				v8 = nil	
			end 
	
			if v9 then	
				v9:Disconnect() 
				v9 = nil 
			end 
 
			if v10 then	
				v10:Disconnect() 
				v10 = nil	
			end	
 
			tbl1 = {}	
			flag5 = false 
		end,	
		function()	
			if v8 then 
				return	
			end 
 
			v8 = UserInputService.InputBegan:Connect(function(input, gameProcessed) 
				if gameProcessed then	
					return 
				end 
 
				if input.KeyCode then	
					tbl1[input.KeyCode] = true 
				end 
	
				if input.KeyCode == Space and flag6 then	
					flag5 = true 
				end 
			end) 
			v9 = UserInputService.InputEnded:Connect(function(input, gameProcessed)	
				if gameProcessed then	
					return 
				end 
	
				if input.KeyCode then 
					tbl1[input.KeyCode] = false	
				end 
	
				if input.KeyCode == Space then	
					flag5 = false 
				end 
			end) 
			v10 = UserInputService.InputChanged:Connect(function(input, _) 
				if input.UserInputType == Enum.UserInputType.Gamepad1 then	
					if input.KeyCode == Enum.KeyCode.Thumbstick1 then 
						Vector3.new(input.Position.X, 0, -input.Position.Y)	
					end	
				end 
			end)	
		end 
	
	local func7	
 
	func7, disconnectInputs =	
		function() 
			local zero = Vector3.zero 
			pcall(function() 
				local PlayerModule = LocalPlayer2.PlayerScripts:WaitForChild("PlayerModule")	
				local ControlModule = require(PlayerModule:WaitForChild("ControlModule")) 
 
				if ControlModule then 
					zero = ControlModule:GetMoveVector()	
				end 
			end) 
			return zero	
		end,	
		func6 
 
	local func8 
	
	func8, getMobileMovement =	
		function() 
			if UserInputService.TouchEnabled then 
				local v1 = getMobileMovement()	
				if v1.Magnitude > 0 then 
					local CFrame1 = workspace.CurrentCamera.CFrame	
					local LookVector = CFrame1.LookVector 
					local Z = v1.Z	
					local v2 = CFrame1.RightVector * v1.X	
					local v3 = LookVector * -Z 
					local vector3 = Vector3 
					local v4 = v2 + v3 
					local v5 = vector3.new(v4.X, 0, v4.Z) 
					return v5.Magnitude > 0 and v5.Unit or Vector3.zero	
				end 
			end	
	
			local CFrame2 = workspace.CurrentCamera.CFrame 
			local zero = Vector3.zero	
 
			if tbl1[Enum.KeyCode.W] then	
				zero = zero + CFrame2.LookVector	
			end 
	
			if tbl1[Enum.KeyCode.S] then 
				zero = zero - CFrame2.LookVector 
			end 
	
			if tbl1[Enum.KeyCode.A] then 
				zero = zero - CFrame2.RightVector 
			end 
	
			if tbl1[Enum.KeyCode.D] then 
				zero = zero + CFrame2.RightVector 
			end	
	
			local vector31 = Vector3.new(zero.X, 0, zero.Z) 
			return vector31.Magnitude > 0 and vector31.Unit or Vector3.zero 
		end, 
		func7	
	
	local func9 
 
	func9, getDirection =	
		function() 
			if connection then	
				return 
			end	
			connection = RunService.RenderStepped:Connect(function(deltaTime)	
				if flag4 and HumanoidRootPart and v5 then 
					local v1 = getDirection() 
					if v1.Magnitude > 0 then 
						HumanoidRootPart.CFrame = HumanoidRootPart.CFrame + v1 * num2 * deltaTime 
					end	
				end 
				if flag5 and flag6 and HumanoidRootPart then	
					local humanoidRootPart = HumanoidRootPart	
					humanoidRootPart.CFrame = humanoidRootPart.CFrame + Vector3.new(0, num3, 0) 
				end	
			end) 
		end,	
		func8	
 
	connectRenderStepped = func9	
 
	disconnectRenderStepped, func10 = 
		function() 
			if connection then	
				connection:Disconnect() 
				connection = nil 
			end 
		end,	
		function(arg1) 
			v5 = arg1 
			HumanoidRootPart = v5:WaitForChild("HumanoidRootPart")	
			Humanoid = v5:WaitForChild("Humanoid")	
			HumanoidRootPart.Anchored = false 
 
			if flag4 then 
				Humanoid.WalkSpeed = 0	
			else	
				Humanoid.WalkSpeed = 16 
			end 
		end	
end 
	
local Workspace, RunService1 
	
do	
	local Character 
	setupCharacter, Character = func10, LocalPlayer2.Character 
 
	if Character then 
		setupCharacter(LocalPlayer2.Character)	
	end 
	
	LocalPlayer2.CharacterAdded:Connect(setupCharacter)	
	MainTab:CreateToggle( 
		{	
			Name = "Modo deslizamiento", 
			CurrentValue = false,	
			Flag = "slidetoggle",	
			Callback = function(value) 
				flag4 = value	
 
				if flag4 or flag6 then 
					connectInputs() 
					connectRenderStepped()	
				else 
					disconnectInputs() 
					disconnectRenderStepped() 
				end	
 
				if Humanoid then 
					Humanoid.WalkSpeed = value and 0 or 16	
				end	
			end, 
		} 
	) 
	MainTab:CreateSlider(	
		{	
			Name = "Velocidad deslizarse", 
			Range = {1, 500}, 
			Increment = 1,	
			Suffix = " velocidad", 
			CurrentValue = num2,	
			Flag = "sliderws", 
			Callback = function(value)	
				num2 = value	
			end, 
		} 
	) 
	MainTab:CreateToggle( 
		{	
			Name = "Salto Deslizado", 
			CurrentValue = false,	
			Flag = "jumptoggle",	
			Callback = function(value) 
				flag6 = value	
				if value then 
					connectInputs()	
					connectRenderStepped()	
 
					if UserInputService.TouchEnabled then	
						createJumpButton() 
					end 
				else 
					local cleanupJumpButtonRef = cleanupJumpButton	
					flag5 = false 
					cleanupJumpButtonRef() 
 
					if not flag4 then	
						disconnectInputs() 
						disconnectRenderStepped() 
					end	
				end	
			end, 
		} 
	) 
	MainTab:CreateSlider(	
		{	
			Name = "Altura del Salto", 
			Range = {0.01, 7}, 
			Increment = 0.01,	
			Suffix = " altura", 
			CurrentValue = num3,	
			Flag = "sliderjumpheight", 
			Callback = function(value)	
				num3 = value	
			end, 
		} 
	) 
	local Button1 = MainTab:CreateButton( 
		{	
			Name = "Salto infinito", 
			Callback = function()	
				local env = _G	
				env.infinjump = not env.infinjump 
	
				if env.infinJumpStarted == nil then 
					_G.infinJumpStarted = true	
					local LocalPlayer = game:GetService("Players").LocalPlayer	
					local Mouse = LocalPlayer:GetMouse() 
					local UserInputService = game:GetService("UserInputService")	
					Mouse.KeyDown:Connect(function(arg1) 
						if _G.infinjump and arg1:byte() == 32 then 
							local v1 = 
								LocalPlayer.Character	
									and LocalPlayer.Character:FindFirstChildOfClass("Humanoid") 
							if v1 then 
								v1:ChangeState("Jumping") 
								wait()	
								v1:ChangeState("Seated") 
							end 
						end	
					end)	
					UserInputService.JumpRequest:Connect(function() 
						if _G.infinjump then 
							local v1 = 
								LocalPlayer.Character	
									and LocalPlayer.Character:FindFirstChildOfClass("Humanoid")	
							if v1 then 
								v1:ChangeState("Jumping") 
								wait()	
								v1:ChangeState("Seated") 
							end	
						end 
					end)	
				end	
			end, 
		} 
	) 
	local gameRef2 
	gameRef2, Button = game, Button1	
	local LocalPlayer3 = gameRef2:GetService("Players").LocalPlayer 
	local flag7 = false	
	local num4 = 1	
	local v11 
	local Humanoid1	
	MainTab:CreateToggle( 
		{	
			Name = "Animación Paja",	
			CurrentValue = false, 
			Flag = "PajaToggle",	
			Callback = function(value) 
				flag7 = value 
				Humanoid1 = (LocalPlayer3.Character 
					or LocalPlayer3.CharacterAdded:Wait()):FindFirstChildWhichIsA("Humanoid")	
 
				if flag7 then 
					task.spawn(function() 
						while flag7 and Humanoid1 do	
							if v11 then 
								v11:Stop() 
								v11 = nil	
							end	
 
							local v1 = Humanoid1.RigType == Enum.HumanoidRigType.R15 
							local animation = Instance.new("Animation") 
							animation.AnimationId =	
								v1 and "rbxassetid://698251653" or "rbxassetid://72042024"	
							v11 = Humanoid1:LoadAnimation(animation) 
							local v2 = v1 and 0.7 or 0.65 
							v11:Play()	
							v11:AdjustSpeed(num4) 
							v11.TimePosition = 0.6	
 
							while v11 and flag7 and v11.TimePosition < v2 do	
								task.wait(0.05)	
								v11:AdjustSpeed(num4) 
							end 
 
							if v11 then 
								v11:Stop()	
								v11 = nil 
							end	
						end	
					end) 
				elseif v11 then	
					v11:Stop() 
					v11 = nil	
				end	
			end, 
		}	
	) 
	MainTab:CreateSlider( 
		{ 
			Name = "Velocidad de Animación",	
			Range = {0.1, 1}, 
			Increment = 0.1, 
			Suffix = "x", 
			CurrentValue = num4,	
			Flag = "SpeedSlider", 
			Callback = function(value) 
				num4 = value	
				if v11 then	
					v11:AdjustSpeed(num4) 
				end 
			end, 
		}	
	)	
	LocalPlayer3.CharacterAdded:Connect(function(character) 
		Humanoid1 = character:WaitForChild("Humanoid") 
		if flag7 then	
			task.spawn(function() 
				while flag7 and Humanoid1 do	
					if v11 then 
						v11:Stop()	
						v11 = nil	
					end 
 
					local v1 = Humanoid1.RigType == Enum.HumanoidRigType.R15 
					local animation = Instance.new("Animation") 
					animation.AnimationId =	
						v1 and "rbxassetid://698251653" or "rbxassetid://72042024" 
					v11 = Humanoid1:LoadAnimation(animation)	
					local v2 = v1 and 0.7 or 0.65	
					v11:Play() 
					v11:AdjustSpeed(num4)	
					v11.TimePosition = 0.6 
	
					while v11 and flag7 and v11.TimePosition < v2 do	
						task.wait(0.05) 
						v11:AdjustSpeed(num4)	
					end 
 
					if v11 then 
						v11:Stop()	
						v11 = nil 
					end 
				end 
			end)	
		end 
	end) 
	local flag30	
	local num13	
	local v12 
	local v13 
 
	local function func11()	
		flag30 = false	
 
		if v12 then 
			v12:Disconnect()	
			v12 = nil 
		end	
 
		if v13 then	
			v13:Disconnect()	
			v13 = nil 
		end 
 
		local LocalPlayer = game.Players.LocalPlayer 
	
		if LocalPlayer.Character then 
			local v1 =	
				LocalPlayer.Character:FindFirstChild("HumanoidRootPart")	
					or LocalPlayer.Character:FindFirstChild("Torso") 
					or LocalPlayer.Character:FindFirstChild("UpperTorso")	
			if v1 then 
				v1.Velocity = Vector3.new(0, 0, 0)	
			end	
		end 
	end	
 
	local mainTab3 = MainTab 
	local tbl2 = {} 
	
	local function func12() 
		func11() 
		flag30 = true 
		num13 = 0.1	
		local gameRef = game 
		local LocalPlayer = gameRef.Players.LocalPlayer 
		v12 = gameRef:GetService("RunService").Stepped:Connect(function()	
			if flag30 and LocalPlayer.Character then	
				for _, descendant in ipairs(LocalPlayer.Character:GetDescendants()) do 
					if descendant:IsA("BasePart") then 
						descendant.CanCollide = false 
					end	
				end	
			end 
		end) 
		v13 = LocalPlayer.CharacterAdded:Connect(function(character)	
			if flag30 then 
				character:WaitForChild("HumanoidRootPart", 5)	
				for _, descendant in ipairs(character:GetDescendants()) do 
					if descendant:IsA("BasePart") then	
						descendant.CanCollide = false	
					end 
				end 
			end 
		end) 
		task.spawn(function()	
			while flag30 do 
				game:GetService("RunService").Heartbeat:Wait()	
				local Character = LocalPlayer.Character	
				local v1 = 
					Character	
						and (Character:FindFirstChild("HumanoidRootPart") 
							or Character:FindFirstChild("Torso")	
							or Character:FindFirstChild("UpperTorso"))	
 
				while flag30 and (not Character or not v1) do	
					game:GetService("RunService").Heartbeat:Wait() 
					Character = LocalPlayer.Character 
					v1 = 
						Character	
							and (Character:FindFirstChild("HumanoidRootPart") 
								or Character:FindFirstChild("Torso") 
								or Character:FindFirstChild("UpperTorso")) 
				end	
 
				if flag30 then 
					local Velocity = v1.Velocity	
					v1.Velocity = Velocity * 10000 + Vector3.new(0, 10000, 0)	
					game:GetService("RunService").RenderStepped:Wait() 
 
					if flag30 and v1 then 
						v1.Velocity = Velocity	
						game:GetService("RunService").Stepped:Wait()	
 
						if flag30 and v1 then 
							local v2 = num13	
							v1.Velocity = Velocity + Vector3.new(0, v2, 0) 
							num13 = -v2	
							continue 
						end	
					end	
				end 
 
				break 
			end 
		end)	
	end 
	
	tbl2.Name = "WalkFling"	
	tbl2.CurrentValue = false 
	tbl2.Flag = "WalkFlingToggle"	
 
	function tbl2.Callback(arg1)	
		if arg1 then	
			func12() 
		else	
			func11() 
		end 
	end 
	
	mainTab3:CreateToggle(tbl2) 
	local flag8 = false 
	local num5 = 10 
	local num6 = 0	
	local connection1 
	MainTab:CreateToggle( 
		{	
			Name = "Spin",	
			CurrentValue = false, 
			Flag = "SpinToggle", 
			Callback = function(value) 
				flag8 = value	
				if value then	
					if connection1 then 
						connection1:Disconnect() 
					end	
					connection1 = game:GetService( 
						"RunService"	
					).Heartbeat:Connect(function(deltaTime) 
						if flag8 then	
							local Character = game.Players.LocalPlayer.Character	
							if Character and Character:FindFirstChild("HumanoidRootPart") then 
								num6 = num6 + num5 * deltaTime 
								Character.HumanoidRootPart.CFrame = 
									Character.HumanoidRootPart.CFrame 
										* CFrame.Angles(0, math.rad(num5), 0)	
							end 
						end	
					end)	
				else 
					if connection1 then	
						connection1:Disconnect() 
						connection1 = nil	
					end	
					num6 = 0 
				end	
			end, 
		} 
	) 
	MainTab:CreateSlider(	
		{ 
			Name = "Velocidad de Spin", 
			Range = {1, 50}, 
			Increment = 1,	
			Suffix = "vel", 
			CurrentValue = num5, 
			Flag = "SpinSpeedSlider",	
			Callback = function(value)	
				num5 = value 
			end, 
		} 
	)	
	local connection2	
	local Button2 = MainTab:CreateButton( 
		{ 
			Name = "Respawn",	
			Callback = function() 
				local LocalPlayer = game.Players.LocalPlayer	
				local v1 = LocalPlayer.Character or LocalPlayer.CharacterAdded:Wait() 
	
				for _, v2 in pairs({"Head", "Torso", "UpperTorso"}) do	
					local v3 = v1:FindFirstChild(v2) 
					if v3 then 
						v3:Destroy() 
						break 
					end	
				end 
			end,	
		}	
	) 
	local mainTab4	
	mainTab4, Button = MainTab, Button2 
	local mainTab5	
	Button, mainTab5 =	
		mainTab4:CreateButton( 
			{	
				Name = "Respawn Guardando posición", 
				Callback = function() 
					local LocalPlayer = game.Players.LocalPlayer 
					local v1 = LocalPlayer.Character or LocalPlayer.CharacterAdded:Wait()	
					local HumanoidRootPart = v1:FindFirstChild("HumanoidRootPart") 
 
					if HumanoidRootPart then 
						local CFrame1 = HumanoidRootPart.CFrame	
 
						if connection2 then 
							connection2:Disconnect()	
						end	
 
						connection2 = LocalPlayer.CharacterAdded:Connect(function(character) 
							local HumanoidRootPart = character:WaitForChild("HumanoidRootPart", 5) 
	
							if HumanoidRootPart then	
								HumanoidRootPart.CFrame = CFrame1 
							end 
	
							connection2:Disconnect() 
							connection2 = nil	
						end) 
	
						for _, v2 in pairs({"Head", "Torso", "UpperTorso"}) do	
							local v3 = v1:FindFirstChild(v2) 
							if v3 then 
								v3:Destroy() 
								break 
							end	
						end 
					end	
				end,	
			} 
		),	
		MainTab 
	Button = mainTab5:CreateButton(	
		{	
			Name = "Interacciones instantaneas (Quitar cooldown)", 
			Callback = function()	
				for _, descendant in pairs(game:GetService("Workspace"):GetDescendants()) do 
					if descendant:IsA("ProximityPrompt") then 
						descendant.HoldDuration = 0 
					end	
				end 
				game:GetService( 
					"ProximityPromptService" 
				).PromptButtonHoldBegan:Connect(function(arg1)	
					arg1.HoldDuration = 0 
				end) 
			end,	
		}	
	) 
	Button = MainTab:CreateButton( 
		{ 
			Name = "Gravedad 0",	
			Callback = function()	
				local LocalPlayer = game:GetService("Players").LocalPlayer 
				local Gravity = workspace.Gravity 
				coroutine.wrap(function()	
					workspace.Gravity = 0 
					local Humanoid = LocalPlayer.Character:FindFirstChildWhichIsA("Humanoid")	
 
					if Humanoid then	
						Humanoid.Sit = true	
						task.wait(0.1) 
						Humanoid.RootPart.CFrame = 
							Humanoid.RootPart.CFrame * CFrame.Angles(math.pi * 0.5, 0, 0) 
 
						for _, track in ipairs(Humanoid:GetPlayingAnimationTracks()) do	
							track:Stop() 
						end	
					end	
 
					game:GetService("UserInputService").JumpRequest:Connect(function()	
						workspace.Gravity = Gravity 
					end)	
				end)()	
			end, 
		}	
	) 
	local flag9 = false 
	local connection3 
	local tbl3 = {}	
	MainTab:CreateToggle( 
		{ 
			Name = "Noclip Act/Des", 
			Flag = "NoclipToggle",	
			CurrentValue = false, 
			Callback = function(value) 
				local gameRef = game	
				flag9 = value	
				local Character = gameRef.Players.LocalPlayer.Character 
 
				if flag9 then 
					local GetDescendants = Character.GetDescendants	
					local ipairsRef = ipairs	
					tbl3 = {} 
 
					for _, v1 in ipairsRef(GetDescendants(Character)) do	
						if v1:IsA("BasePart") then 
							tbl3[v1] = v1.CanCollide	
						end 
					end	
	
					connection3 = game:GetService("RunService").Stepped:Connect(function() 
						for k in pairs(tbl3) do 
							if k and k:IsA("BasePart") then 
								k.CanCollide = false 
							end	
						end 
					end)	
				else	
					if connection3 then 
						connection3:Disconnect()	
						connection3 = nil 
					end	
	
					for k, v2 in pairs(tbl3) do 
						if k and k:IsA("BasePart") then	
							k.CanCollide = v2 
						end 
					end 
	
					tbl3 = {} 
				end 
			end, 
		}	
	) 
	local UserInputService1 = game:GetService("UserInputService") 
	Workspace = game:GetService("Workspace")	
	local Players1 = game:GetService("Players")	
	RunService1 = game:GetService("RunService") 
	local CoreGui1 = game:GetService("CoreGui") 
	local LocalPlayer4 = Players1.LocalPlayer 
	local v14	
	local Humanoid2	
	local HumanoidRootPart1 
	local flag10 = false 
	local num7 = 50	
	local connection4 
	local screenGui	
	local flag11 = false 
	local tbl4 = {Up = false, Down = false}	
	
	local function func13() 
		local zero = Vector3.zero 
		pcall(function() 
			local PlayerModule = LocalPlayer4.PlayerScripts:WaitForChild("PlayerModule") 
			local ControlModule = require(PlayerModule:WaitForChild("ControlModule"))	
 
			if ControlModule then	
				zero = ControlModule:GetMoveVector()	
			end 
		end)	
		return zero 
	end	
	
	local function func14() 
		if not UserInputService1.TouchEnabled or screenGui then	
			return 
		end 
 
		screenGui = Instance.new("ScreenGui")	
		screenGui.Name = "MobileFlyControls" 
		screenGui.ResetOnSpawn = false 
 
		if	
			not pcall(function() 
				screenGui.Parent = gethui and gethui() or CoreGui1 
			end)	
		then	
			screenGui.Parent = LocalPlayer4:WaitForChild("PlayerGui") 
		end 
 
		local uDim2 = UDim2.new(0, 80, 0, 80)	
	
		local function func(name, position, text, arg4, arg5) 
			local textButton = Instance.new("TextButton") 
			textButton.Name = name	
			textButton.Size = uDim2 
			textButton.Position = position	
			textButton.Text = text 
			textButton.TextScaled = true	
			textButton.Font = Enum.Font.GothamBold	
			textButton.BackgroundColor3 = Color3.fromRGB(50, 50, 50) 
			textButton.TextColor3 = Color3.new(1, 1, 1) 
			textButton.AutoButtonColor = false 
			textButton.Parent = screenGui 
			local uiCorner = Instance.new("UICorner")	
			uiCorner.CornerRadius = UDim.new(0.2, 0) 
			uiCorner.Parent = textButton	
			textButton.MouseButton1Down:Connect(function()	
				arg4() 
				textButton.BackgroundColor3 = Color3.fromRGB(80, 80, 80)	
			end) 
			textButton.MouseButton1Up:Connect(function()	
				arg5()	
				textButton.BackgroundColor3 = Color3.fromRGB(50, 50, 50) 
			end)	
			return textButton 
		end 
 
		func(	
			"Up", 
			UDim2.new(1, -100, 1, -200), 
			"▲", 
			function()	
				tbl4.Up = true 
			end, 
			function()	
				tbl4.Up = false	
			end 
		) 
		func( 
			"Down",	
			UDim2.new(1, -100, 1, -100),	
			"▼", 
			function() 
				tbl4.Down = true	
			end, 
			function()	
				tbl4.Down = false 
			end	
		)	
	end 
 
	local function func15() 
		if screenGui then 
			screenGui:Destroy()	
			screenGui = nil 
		end	
		for k in pairs(tbl4) do	
			tbl4[k] = false 
		end	
	end 
	
	local mainTab6	
 
	mainTab6, ToggleFly =	
		MainTab, 
		function(arg1) 
			if not HumanoidRootPart1 or not Humanoid2 then 
				return	
			end 
 
			flag10 = arg1 
	
			if flag10 then 
				if UserInputService1.TouchEnabled then 
					func14()	
				end	
 
				local enum = Enum 
				Humanoid2:SetStateEnabled(enum.HumanoidStateType.FallingDown, false) 
				Humanoid2:ChangeState(enum.HumanoidStateType.Physics)	
				connection4 = RunService1.RenderStepped:Connect(function()	
					local vector3 = Vector3.new() 
					local CFrame1 = Workspace.CurrentCamera.CFrame 
					local vector31 = Vector3.new(0, 1, 0)	
 
					if UserInputService1.TouchEnabled then	
						local v1 = func13() 
						if v1.Magnitude > 0 then	
							local X = v1.X	
							local RightVector = CFrame1.RightVector 
							local LookVector = CFrame1.LookVector 
							local Z = v1.Z 
							vector3 = vector3 + (RightVector * X + LookVector * -Z) 
						end	
					else 
						local LookVector1 = CFrame1.LookVector	
						local RightVector1 = CFrame1.RightVector	
 
						if UserInputService1:IsKeyDown(Enum.KeyCode.W) then	
							vector3 = vector3 + LookVector1 
						end	
	
						if UserInputService1:IsKeyDown(Enum.KeyCode.S) then 
							vector3 = vector3 - LookVector1	
						end 
 
						if UserInputService1:IsKeyDown(Enum.KeyCode.A) then 
							vector3 = vector3 - RightVector1	
						end 
 
						if UserInputService1:IsKeyDown(Enum.KeyCode.D) then 
							vector3 = vector3 + RightVector1	
						end 
					end 
	
					if UserInputService1:IsKeyDown(Enum.KeyCode.Space) or tbl4.Up then	
						vector3 = vector3 + vector31 
					end 
 
					if UserInputService1:IsKeyDown(Enum.KeyCode.LeftShift) or tbl4.Down then	
						vector3 = vector3 - vector31	
					end 
 
					if vector3.Magnitude == 0 then	
						HumanoidRootPart1.Velocity = Vector3.new(0, 0, 0) 
					else	
						HumanoidRootPart1.Velocity = vector3.Unit * num7 
					end	
				end)	
			else 
				if connection4 then 
					connection4:Disconnect() 
					connection4 = nil 
				end	
 
				local enum1 = Enum	
				Humanoid2:SetStateEnabled(enum1.HumanoidStateType.FallingDown, true)	
				Humanoid2:ChangeState(enum1.HumanoidStateType.Freefall) 
				func15()	
			end 
		end	
	
	FlyToggle = mainTab6:CreateToggle( 
		{	
			Name = "Volar Gravedad 0", 
			CurrentValue = false, 
			Callback = function(value) 
				if value and not flag11 then	
					flag11 = true 
					v14 = LocalPlayer4.Character or LocalPlayer4.CharacterAdded:Wait() 
					Humanoid2 = v14:FindFirstChildWhichIsA("Humanoid") 
					HumanoidRootPart1 = v14:FindFirstChild("HumanoidRootPart")	
					LocalPlayer4.CharacterAdded:Connect(function(character) 
						character:WaitForChild("HumanoidRootPart") 
						character:WaitForChild("Humanoid")	
						v14 = character	
						Humanoid2 = v14:FindFirstChildWhichIsA("Humanoid") 
						HumanoidRootPart1 = v14:FindFirstChild("HumanoidRootPart") 
 
						if flag10 then	
							ToggleFly(false)	
							task.wait(0.1) 
							ToggleFly(true) 
						end	
					end) 
				end	
				ToggleFly(value) 
			end,	
		}	
	) 
	FlySpeedSlider = MainTab:CreateSlider( 
		{ 
			Name = "Velocidad Gravedad 0", 
			Range = {0, 300},	
			Increment = 5, 
			Suffix = " Velocidad",	
			CurrentValue = num7,	
			Callback = function(value) 
				num7 = value	
			end, 
		}	
	)	
end 
	
local Lighting 
 
do 
	local LocalPlayer5 = game:GetService("Players").LocalPlayer	
	local CameraMaxZoomDistance = LocalPlayer5.CameraMaxZoomDistance 
	local flag12 = false 
	local mainTab7 = MainTab 
	local tbl5 = {}	
 
	local function func16(arg1) 
		flag12 = arg1	
		if flag12 then	
			CameraMaxZoomDistance = LocalPlayer5.CameraMaxZoomDistance 
			LocalPlayer5.CameraMaxZoomDistance = 4000 
		else 
			LocalPlayer5.CameraMaxZoomDistance = CameraMaxZoomDistance or 128	
		end	
	end 
 
	tbl5.Name = "Zoom sin limite"	
	tbl5.CurrentValue = false 
	
	function tbl5.Callback(arg1) 
		func16(arg1)	
	end	
 
	local gameRef3 
	ZoomToggle, gameRef3 = mainTab7:CreateToggle(tbl5), game 
	Lighting = gameRef3:GetService("Lighting") 
	local FogStart = Lighting.FogStart	
	local FogEnd = Lighting.FogEnd 
	local FogColor = Lighting.FogColor	
	Toggle = MainTab:CreateToggle(	
		{ 
			Name = "Quitar Fog",	
			CurrentValue = false, 
			Flag = "RemoveFogToggle",	
			Callback = function(value)	
				if value then 
					Lighting.FogStart = 1000000	
					Lighting.FogEnd = 1000000 
				else 
					Lighting.FogStart = FogStart 
					Lighting.FogEnd = FogEnd	
					Lighting.FogColor = FogColor 
				end 
			end, 
		}	
	) 
	local flag13 = false 
	local FieldOfView = workspace.CurrentCamera.FieldOfView	
	MainTab:CreateToggle(	
		{ 
			Name = "FOV", 
			CurrentValue = false, 
			Flag = "FOVEnabledToggle",	
			Callback = function(value)	
				flag13 = value 
				if value then 
					workspace.CurrentCamera.FieldOfView = FieldOfView	
				else 
					workspace.CurrentCamera.FieldOfView = 70	
				end 
			end,	
		}	
	) 
	MainTab:CreateSlider( 
		{ 
			Name = "Cambiar Fov", 
			Range = {40, 120},	
			Increment = 1, 
			Suffix = "°",	
			CurrentValue = FieldOfView,	
			Flag = "FOVSlider", 
			Callback = function(value)	
				FieldOfView = value 
				if flag13 then	
					workspace.CurrentCamera.FieldOfView = value	
				end 
			end,	
		} 
	) 
	local Players2 = game:GetService("Players") 
	local UserInputService2 = game:GetService("UserInputService")	
	local LocalPlayer6 = Players2.LocalPlayer 
	local Mouse = LocalPlayer6:GetMouse() 
	local HumanoidRootPart2 
	local flag14 = false	
	local flag15 = false 
 
	local function func17()	
		HumanoidRootPart2 = (LocalPlayer6.Character	
			or LocalPlayer6.CharacterAdded:Wait()):WaitForChild("HumanoidRootPart", 5) 
	end 
 
	task.spawn(func17)	
	LocalPlayer6.CharacterAdded:Connect(func17)	
	local flag16 = false 
	local flag17 = false 
	task.spawn(function()	
		while not MainTab do 
			task.wait(0.1)	
		end 
		pcall(function()	
			MainTab:CreateToggle(	
				{ 
					Name = "Control Click Teleport", 
					CurrentValue = false, 
					Flag = "TeleportToggle", 
					Callback = function(value)	
						flag16 = value 
					end,	
				}	
			) 
			MainTab:CreateToggle(	
				{ 
					Name = "Alt + Click Delete",	
					CurrentValue = false,	
					Flag = "AltClickDeleteToggle", 
					Callback = function(value)	
						flag17 = value 
					end, 
				} 
			)	
		end) 
	end) 
	UserInputService2.InputBegan:Connect(function(input, gameProcessed) 
		if gameProcessed then	
			return 
		end 
		if input.UserInputType == Enum.UserInputType.Keyboard then	
			if input.KeyCode == Enum.KeyCode.LeftControl then	
				flag14 = true 
			end 
			if input.KeyCode == Enum.KeyCode.LeftAlt then 
				flag15 = true	
			end	
		end 
	end) 
	UserInputService2.InputEnded:Connect(function(input)	
		if input.UserInputType == Enum.UserInputType.Keyboard then 
			if input.KeyCode == Enum.KeyCode.LeftControl then	
				flag14 = false 
			end	
			if input.KeyCode == Enum.KeyCode.LeftAlt then	
				flag15 = false 
			end 
		end 
	end) 
	Mouse.Button1Down:Connect(function()	
		local Target = Mouse.Target 
	
		if flag16 and flag14 and HumanoidRootPart2 then	
			HumanoidRootPart2.CFrame = CFrame.new(Mouse.Hit.Position) 
		end	
 
		if flag17 and flag15 and Target and Target:IsA("BasePart") then	
			Target:Destroy()	
		end 
	end)	
	local screenGui1 
	local textLabel 
	local connection5 
	local color = Color3.fromRGB(44, 255, 8)	
	local uDim2 = UDim2.new(0.786, 0, 0, 0) 
	local Toggle1 = MainTab:CreateToggle( 
		{ 
			Name = "Mostrar FPS",	
			CurrentValue = false, 
			Flag = "FPS_Toggle", 
			Callback = function(value)	
				if value then	
					screenGui1 = Instance.new("ScreenGui") 
					textLabel = Instance.new("TextLabel") 
					local screenGui1Ref = screenGui1 
					screenGui1Ref.Name = "FPSGui"	
					screenGui1Ref.ResetOnSpawn = false	
					screenGui1Ref.ZIndexBehavior = Enum.ZIndexBehavior.Sibling 
					screenGui1Ref.Parent = gethui and gethui() or game:GetService("CoreGui") 
					local textLabelRef = textLabel	
					textLabelRef.Name = "FpsLabel" 
					textLabelRef.Parent = screenGui1	
					textLabelRef.BackgroundColor3 = Color3.fromRGB(255, 255, 255) 
					textLabelRef.BackgroundTransparency = 1	
					textLabelRef.Position = uDim2	
					textLabelRef.Size = UDim2.new(0, 125, 0, 25) 
					textLabelRef.Font = Enum.Font.SourceSans 
					textLabelRef.TextColor3 = color 
					textLabelRef.TextScaled = true 
					textLabelRef.Text = "FPS: ..."	
					textLabelRef.TextWrapped = true 
					connection5 = RunService1.RenderStepped:Connect(function(deltaTime)	
						if not textLabel or not textLabel.Parent then	
							if connection5 then 
								connection5:Disconnect()	
							end 
							return	
						end	
						textLabel.Text = "FPS: " .. math.round(1 / deltaTime) 
					end)	
				else 
					if screenGui1 then 
						screenGui1:Destroy() 
						screenGui1 = nil	
					end 
					if connection5 then 
						connection5:Disconnect() 
						connection5 = nil	
					end 
				end 
			end,	
		}	
	) 
	local mainTab8 
	mainTab8, Toggle = MainTab, Toggle1 
	mainTab8:CreateColorPicker(	
		{	
			Name = "Color de FPS", 
			Color = color, 
			Flag = "FPS_Color",	
			Callback = function(value) 
				color = value	
				if textLabel then 
					textLabel.TextColor3 = color	
				end	
			end, 
		} 
	) 
	MainTab:CreateSlider( 
		{	
			Name = "Tamaño del texto FPS", 
			Range = {10, 50},	
			Increment = 1,	
			Suffix = "+", 
			CurrentValue = 20,	
			Callback = function(value) 
				if textLabel then	
					textLabel.TextScaled = false	
					textLabel.TextSize = value 
				end	
			end, 
		} 
	) 
	local gameRef4	
	Button, gameRef4 = 
		MainTab:CreateButton( 
			{ 
				Name = "Guardar juego",	
				Callback = function() 
					print("Guardando juego...") 
					saveinstance()	
				end,	
			} 
		), 
		game 
	local Players3 = gameRef4:GetService("Players")	
	local RunService2 = game:GetService("RunService")	
	local UserInputService3 = game:GetService("UserInputService") 
	local CoreGui2 = game:GetService("CoreGui") 
	local LocalPlayer7 = Players3.LocalPlayer	
	local Mouse1 = LocalPlayer7:GetMouse() 
	local v1 = UserInputService3.TouchEnabled and not UserInputService3.KeyboardEnabled	
	local flag18 = false 
	local flag19 = false	
	local num8 = 0.1	
	local num9 = 0 
	local v15 
	local screenGui2 
	local frame 
	local flag20 = false	
	local Position 
	local Position1	
	local func18	
 
	createMobileTouchGui, func18 =	
		function() 
			if not v1 then	
				return	
			end 
	
			if screenGui2 then 
				return 
			end 
	
			screenGui2 = Instance.new("ScreenGui") 
			screenGui2.Name = "AutoClickerTouchGui" 
			screenGui2.ResetOnSpawn = false 
			screenGui2.ZIndexBehavior = Enum.ZIndexBehavior.Sibling	
			screenGui2.DisplayOrder = 999 
			frame = Instance.new("Frame") 
			local frameRef = frame	
			frameRef.Name = "TouchButton"	
			frameRef.Size = UDim2.new(0, 100, 0, 100) 
			frameRef.Position = UDim2.new(0.5, -50, 0.65, -50) 
			frameRef.BackgroundColor3 = Color3.fromRGB(0, 200, 255) 
			frameRef.BackgroundTransparency = 0.3	
			frameRef.BorderSizePixel = 0	
			frameRef.Active = true 
			frameRef.Parent = screenGui2 
			local uiCorner = Instance.new("UICorner")	
			uiCorner.CornerRadius = UDim.new(1, 0) 
			uiCorner.Parent = frame	
			local neonStroke = Instance.new("UIStroke") 
			neonStroke.Name = "NeonStroke"	
			neonStroke.Color = Color3.fromRGB(0, 255, 255)	
			neonStroke.Thickness = 4 
			neonStroke.Transparency = 0 
			neonStroke.Parent = frame 
			local uiGradient = Instance.new("UIGradient") 
			uiGradient.Color = ColorSequence.new(	
				{ 
					ColorSequenceKeypoint.new(0, Color3.fromRGB(0, 200, 255)),	
					ColorSequenceKeypoint.new(1, Color3.fromRGB(0, 100, 200))	
				} 
			)	
			uiGradient.Rotation = 45 
			uiGradient.Parent = frame	
			local icon = Instance.new("TextLabel")	
			icon.Name = "Icon" 
			icon.Size = UDim2.new(1, 0, 0.7, 0)	
			icon.Position = UDim2.new(0, 0, 0, 0) 
			icon.BackgroundTransparency = 1 
			icon.Text = "🎯" 
			icon.TextColor3 = Color3.fromRGB(255, 255, 255)	
			icon.TextSize = 40 
			icon.Font = Enum.Font.GothamBold 
			icon.TextTransparency = 0.2 
			icon.Parent = frame	
			local clickText = Instance.new("TextLabel") 
			clickText.Name = "ClickText" 
			clickText.Size = UDim2.new(1, 0, 0.3, 0)	
			clickText.Position = UDim2.new(0, 0, 0.7, 0)	
			clickText.BackgroundTransparency = 1 
			clickText.Text = "CLICK AQUÍ" 
			clickText.TextColor3 = Color3.fromRGB(255, 255, 255) 
			clickText.TextSize = 12	
			clickText.Font = Enum.Font.GothamBold	
			clickText.TextTransparency = 0.2 
			clickText.Parent = frame 
			local clickCounter = Instance.new("TextLabel")	
			clickCounter.Name = "ClickCounter" 
			clickCounter.Size = UDim2.new(0, 120, 0, 30)	
			clickCounter.Position = UDim2.new(0.5, -60, 1, 10) 
			clickCounter.BackgroundColor3 = Color3.fromRGB(20, 20, 20)	
			clickCounter.BackgroundTransparency = 0.2	
			clickCounter.BorderSizePixel = 0 
			clickCounter.Text = "Clicks: 0" 
			clickCounter.TextColor3 = Color3.fromRGB(0, 255, 255) 
			clickCounter.TextSize = 14 
			clickCounter.Font = Enum.Font.GothamBold	
			clickCounter.Parent = frame 
			local uiCorner1 = Instance.new("UICorner")	
			uiCorner1.CornerRadius = UDim.new(0, 10)	
			uiCorner1.Parent = clickCounter 
			frame:SetAttribute("ClickCount", 0)	
			local imageButton = Instance.new("ImageButton") 
			imageButton.Size = UDim2.new(1, 0, 1, 0)	
			imageButton.BackgroundTransparency = 1	
			imageButton.Parent = frame 
			imageButton.InputBegan:Connect(function(input)	
				if input.UserInputType == Enum.UserInputType.Touch then 
					flag20, Position = true, input.Position 
 
					local function func()	
						if input.UserInputState == Enum.UserInputState.End then 
							flag20 = false 
						end 
					end	
 
					Position1 = frame.Position 
					input.Changed:Connect(func)	
				end	
			end) 
			imageButton.InputChanged:Connect(function(input) 
				if input.UserInputType == Enum.UserInputType.Touch and flag20 then 
					local uDim2 = UDim2	
					local v1 = input.Position - Position	
					local frameRef = frame 
					local new = uDim2.new 
					local Scale = Position1.X.Scale	
					local X = v1.X 
					local Offset = Position1.X.Offset	
					local Y = Position1.Y 
					frameRef.Position = new(Scale, Offset + X, Y.Scale, Position1.Y.Offset + v1.Y)	
				end	
			end) 
			local spawnRef = spawn 
			spawnRef(function() 
				while frame and frame.Parent do 
					if flag18 then	
						for i = 1, 10 do 
							frame.Size = UDim2.new(0, 100 + i, 0, 100 + i)	
							neonStroke.Thickness = 4 + i * 0.2	
							task.wait(0.03) 
						end	
						for i1 = 10, 1, -1 do 
							frame.Size = UDim2.new(0, 100 + i1, 0, 100 + i1)	
							neonStroke.Thickness = 4 + i1 * 0.2	
							task.wait(0.03) 
						end	
					else 
						task.wait(0.1) 
					end 
				end	
			end) 
			spawnRef(function() 
				while frame and frame.Parent do 
					if flag18 then	
						for i = 0, 360, 5 do 
							uiGradient.Rotation = i 
							task.wait(0.03)	
						end	
					else 
						task.wait(0.1) 
					end 
				end	
			end)	
 
			if 
				not pcall(function()	
					screenGui2.Parent = gethui and gethui() or CoreGui2 
				end)	
			then 
				screenGui2.Parent = LocalPlayer7:WaitForChild("PlayerGui")	
			end	
		end, 
		function() 
			if screenGui2 then 
				screenGui2:Destroy() 
				screenGui2 = nil	
				frame = nil 
			end	
		end	
 
	destroyMobileTouchGui = func18	
	local func19 
	
	func19, performClick =	
		function() 
			if v15 then	
				v15:Disconnect() 
				v15 = nil 
			end 
			v15 = RunService2.Heartbeat:Connect(function()	
				if flag18 and flag19 then 
					performClick() 
				end 
			end)	
		end, 
		function() 
			local v2 = tick()	
	
			if v2 - num9 < num8 then 
				return 
			end 
	
			num9 = v2	
 
			if v1 and frame then 
				local AbsolutePosition = frame.AbsolutePosition	
				local AbsoluteSize = frame.AbsoluteSize 
				local v3 = AbsolutePosition.X + AbsoluteSize.X / 2	
				local v4 = AbsolutePosition.Y + AbsoluteSize.Y / 2 
				pcall(function()	
					local VirtualInputManager = game:GetService("VirtualInputManager")	
					local gameRef = game 
					VirtualInputManager:SendMouseButtonEvent(v3, v4, 0, true, gameRef, 0) 
					task.wait(0.01) 
					VirtualInputManager:SendMouseButtonEvent(v3, v4, 0, false, gameRef, 0) 
				end)	
				local v5 = (frame:GetAttribute("ClickCount") or 0) + 1 
				frame:SetAttribute("ClickCount", v5)	
				local ClickCounter = frame:FindFirstChild("ClickCounter")	
 
				if ClickCounter then	
					ClickCounter.Text = "Clicks: " .. tostring(v5) 
				end	
	
				local spawnRef = spawn 
				spawnRef(function()	
					local frame1 = Instance.new("Frame") 
					frame1.Size = UDim2.new(0, 20, 0, 20) 
					frame1.Position = UDim2.new(0.5, -10, 0.5, -10) 
					frame1.BackgroundColor3 = Color3.fromRGB(255, 255, 255)	
					frame1.BackgroundTransparency = 0.5 
					frame1.BorderSizePixel = 0 
					frame1.ZIndex = 10 
					frame1.Parent = frame	
					local uiCorner = Instance.new("UICorner") 
					uiCorner.CornerRadius = UDim.new(1, 0) 
					uiCorner.Parent = frame1	
	
					for i = 1, 10 do 
						frame1.Size = UDim2.new(0, 20 + i * 10, 0, 20 + i * 10) 
						frame1.Position = UDim2.new(0.5, -(10 + i * 5), 0.5, -(10 + i * 5)) 
						frame1.BackgroundTransparency = 0.5 + i * 0.05	
						task.wait(0.02)	
					end 
 
					frame1:Destroy()	
				end) 
				spawnRef(function()	
					local Icon = frame:FindFirstChild("Icon") 
					if Icon then	
						Icon.TextTransparency = 0	
						task.wait(0.05) 
						Icon.TextTransparency = 0.2 
					end 
				end) 
			else	
				pcall(function() 
					mouse1click()	
				end)	
 
				if Mouse1.Target then	
					pcall(function() 
						local ClickDetector = Mouse1.Target:FindFirstChildOfClass("ClickDetector")	
	
						if not ClickDetector and Mouse1.Target.Parent then 
							ClickDetector = Mouse1.Target.Parent:FindFirstChildOfClass(	
								"ClickDetector" 
							) 
						end 
	
						if ClickDetector then 
							fireclickdetector(ClickDetector) 
						end 
					end)	
				end 
 
				pcall(function()	
					local VirtualInputManager = game:GetService("VirtualInputManager")	
					local gameRef = game 
					VirtualInputManager:SendMouseButtonEvent( 
						Mouse1.X, 
						Mouse1.Y,	
						0,	
						true, 
						gameRef, 
						0	
					) 
					task.wait(0.01)	
					VirtualInputManager:SendMouseButtonEvent( 
						Mouse1.X,	
						Mouse1.Y,	
						0, 
						false, 
						gameRef, 
						0 
					)	
				end) 
			end	
		end	
 
	local func20	
 
	startAutoClicker, func20 =	
		func19,	
		function() 
			if v15 then	
				v15:Disconnect() 
				v15 = nil 
			end 
			flag18 = false	
		end 
 
	local CharacterRemoving, func21 
	
	CharacterRemoving, stopAutoClicker, func21 = 
		LocalPlayer7.CharacterRemoving, 
		func20,	
		function()	
			stopAutoClicker() 
		end 
 
	CharacterRemoving:Connect(func21)	
	Players3.PlayerRemoving:Connect(function(player)	
		if player == LocalPlayer7 then 
			stopAutoClicker() 
			destroyMobileTouchGui()	
		end 
	end)	
	MainTab:CreateToggle( 
		{	
			Name = "Auto Clicker",	
			CurrentValue = false, 
			Flag = "AutoClickerToggle", 
			Callback = function(value) 
				flag19 = value 
				flag18 = value	
 
				if value then	
					if v1 then	
						createMobileTouchGui() 
					end	
					startAutoClicker() 
				else	
					if v1 then	
						destroyMobileTouchGui() 
					end	
					stopAutoClicker() 
				end 
			end, 
		}	
	) 
 
	if not v1 then 
		MainTab:CreateKeybind(	
			{ 
				Name = "Tecla de Activacion", 
				CurrentKeybind = "E",	
				HoldToInteract = false,	
				Flag = "AutoClickerKeybind", 
				Callback = function(_) 
					if flag19 then 
						flag18 = not flag18	
					end	
				end, 
			} 
		)	
	end 
	
	MainTab:CreateSlider( 
		{	
			Name = "Velocidad",	
			Range = {0.01, 1}, 
			Increment = 0.01, 
			Suffix = "s", 
			CurrentValue = num8, 
			Flag = "ClickDelaySlider",	
			Callback = function(value) 
				num8 = value	
			end,	
		} 
	)	
end 
	
local Toggle2	
 
do	
	local Players4 = game:GetService("Players") 
	local RunService3 = game:GetService("RunService") 
	local UserInputService4 = game:GetService("UserInputService") 
	local CoreGui3 = game:GetService("CoreGui")	
	local StarterGui = game:GetService("StarterGui") 
	local LocalPlayer8 = Players4.LocalPlayer 
	local CurrentCamera = workspace.CurrentCamera 
	local flag21 = false	
	local vector2 = Vector2.new() 
	local num10 = 0 
	local vector3 = Vector3.new()	
	local num11 = 15	
	local num12 = 0.005 
	local tbl6 = {} 
	local Position2 
	local screenGui3	
	local flag22 = false	
	local tbl7 = {Up = false, Down = false} 
	local flag23 = false 
	local flag24 = false	
	local tbl8 = {Left = false, Right = false} 
	local tbl9 = {Forward = false, Back = false, Left = false, Right = false}	
	local v16 
	local ButtonFloat	
	local ButtonFloat1	
	local ButtonFloat2 
 
	local function func22() 
		local zero = Vector3.zero 
		pcall(function()	
			local PlayerModule = LocalPlayer8.PlayerScripts:WaitForChild("PlayerModule") 
			local ControlModule = require(PlayerModule:WaitForChild("ControlModule"))	
	
			if ControlModule then 
				zero = ControlModule:GetMoveVector()	
			end 
		end)	
		return zero	
	end 
	
	LocalPlayer8.CharacterAdded:Connect(function(character) 
		character:WaitForChild("Humanoid") 
		if flag21 then 
			FreezeCharacter()	
		end 
	end) 
 
	if LocalPlayer8.Character then	
		LocalPlayer8.Character:WaitForChild("Humanoid") 
	end 
	
	local function func23()	
		local Character = LocalPlayer8.Character 
		if Character then 
			local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
			if Humanoid then	
				Humanoid.AutoRotate = true	
				Humanoid.WalkSpeed = 16 
				Humanoid.JumpPower = 50 
			end	
		end 
	end	
 
	local function func24()	
		local Character = LocalPlayer8.Character	
		if Character then 
			local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
			if Humanoid then 
				Humanoid.AutoRotate = false 
				Humanoid.WalkSpeed = 0	
				Humanoid.JumpPower = 0 
			end	
		end	
	end 
	
	local func25 
	
	func25, UnfreezeCharacter =	
		function() 
			if not flag21 then	
				return 
			end 
 
			vector2 = Vector2.new(0, vector2.Y)	
			num10 = 0 
			tbl8.Left = false 
			tbl8.Right = false 
		end,	
		func23 
 
	local func26	
	
	func26, ResetCameraView = 
		function() 
			if screenGui3 then 
				return	
			end	
 
			screenGui3 = Instance.new("ScreenGui") 
			local screenGui3Ref = screenGui3	
			screenGui3Ref.Name = "FreecamMobileGui" 
			screenGui3Ref.ResetOnSpawn = false	
			screenGui3Ref.Parent = gethui and gethui() or CoreGui3 
	
			local function func(arg1, right)	
				if arg1 == "Up" then 
					tbl7.Up = right 
				elseif arg1 == "Down" then 
					tbl7.Down = right 
				elseif arg1 == "RollLeft" then	
					tbl8.Left = right 
				elseif arg1 == "RollRight" then	
					tbl8.Right = right	
				elseif arg1 == "MoveF" then 
					tbl9.Forward = right	
				elseif arg1 == "MoveB" then 
					tbl9.Back = right	
				elseif arg1 == "MoveL" then	
					tbl9.Left = right 
				elseif arg1 == "MoveR" then	
					tbl9.Right = right 
				else 
					tbl6[arg1] = right 
				end	
			end 
 
			local function func1(name, position, arg3, arg4) 
				local textButton = Instance.new("TextButton")	
				textButton.Name = name 
				textButton.Size = UDim2.new(0, 60, 0, 60) 
				textButton.Position = position	
				textButton.BackgroundColor3 = Color3.fromRGB(50, 50, 50)	
				textButton.Text = arg4 or name 
				textButton.TextScaled = true 
				textButton.Font = Enum.Font.GothamBold 
				textButton.TextColor3 = Color3.new(1, 1, 1)	
				textButton.AutoButtonColor = false	
				textButton.Parent = screenGui3 
				local uiCorner = Instance.new("UICorner") 
				uiCorner.CornerRadius = UDim.new(0.2, 0)	
				uiCorner.Parent = textButton 
				textButton.InputBegan:Connect(function(input)	
					if 
						input.UserInputType == Enum.UserInputType.Touch	
							or input.UserInputType == Enum.UserInputType.MouseButton1	
					then 
						func(arg3, true) 
						textButton.BackgroundColor3 = Color3.fromRGB(80, 80, 80) 
					end 
				end)	
				textButton.InputEnded:Connect(function(input) 
					if	
						input.UserInputType == Enum.UserInputType.Touch	
							or input.UserInputType == Enum.UserInputType.MouseButton1 
					then	
						func(arg3, false) 
						textButton.BackgroundColor3 = Color3.fromRGB(50, 50, 50)	
					end	
				end) 
				return textButton	
			end 
 
			func1("Up", UDim2.new(1, -100, 1, -200), "Up", "▲") 
			func1("Down", UDim2.new(1, -100, 1, -100), "Down", "▼")	
			local v1 = func1("RollLeft", UDim2.new(0, 20, 0.5, -70), "RollLeft", "⟲") 
			local v2 = func1("RollRight", UDim2.new(0, 20, 0.5, 10), "RollRight", "⟳") 
			local v3 = func1("MoveF", UDim2.new(0, 160, 1, -280), "MoveF", "▲") 
			local v4 = func1("MoveB", UDim2.new(0, 160, 1, -140), "MoveB", "▼")	
			local v5 = func1("MoveL", UDim2.new(0, 100, 1, -210), "MoveL", "◀") 
			local tbl = {} 
			tbl[6], tbl[1], tbl[4], tbl[2], tbl[5], tbl[3] =	
				func1("MoveR", UDim2.new(0, 220, 1, -210), "MoveR", "▶"),	
				v1, 
				v4, 
				v2, 
				v5,	
				v3	
			v16 = tbl 
 
			for _, v6 in ipairs(v16) do	
				v6.Visible = false 
			end	
		end, 
		func25	
	
	local func27 
 
	CreateTouchGui, func27 = 
		func26, 
		function()	
			if screenGui3 then 
				screenGui3:Destroy()	
				screenGui3 = nil	
			end 
	
			for k in pairs(tbl7) do 
				tbl7[k] = false	
			end	
 
			for k1 in pairs(tbl9) do	
				tbl9[k1] = false 
			end 
 
			tbl8.Left = false	
			tbl8.Right = false 
			v16 = nil 
		end 
	
	RemoveTouchGui = func27 
	local func28 
	
	SetAdvancedButtonsVisible, func28 =	
		function(visible) 
			if v16 then 
				for _, v1 in ipairs(v16) do 
					v1.Visible = visible	
				end	
			end 
			if ButtonFloat2 then 
				if visible then	
					ButtonFloat2:Show() 
				else	
					ButtonFloat2:Hide() 
				end	
			end	
		end, 
		function() 
			if ButtonFloat then 
				return 
			end	
 
			ButtonFloat = MainTab:CreateButtonFloat(	
				{	
					Name = "👁", 
					Width = 44,	
					Height = 44, 
					X = 0.5,	
					Y = 0.04,	
					CornerRadius = 22, 
					MobileOnly = true,	
					Draggable = true, 
					Callback = function() 
						flag24 = not flag24 
						pcall(function()	
							StarterGui:SetCoreGuiEnabled(Enum.CoreGuiType.All, not flag24) 
						end) 
 
						if screenGui3 then	
							screenGui3.Enabled = not flag24 
						end 
	
						if flag24 then	
							if ButtonFloat1 then 
								ButtonFloat1:Hide() 
							end 
	
							if ButtonFloat2 then	
								ButtonFloat2:Hide() 
							end 
	
							flag23 = false 
						elseif ButtonFloat1 then	
							ButtonFloat1:Show() 
						end	
					end,	
				} 
			) 
			ButtonFloat:Hide() 
			ButtonFloat1 = MainTab:CreateButtonFloat( 
				{	
					Name = "⚙", 
					Width = 44,	
					Height = 44,	
					X = 0.5, 
					Y = 0.11,	
					CornerRadius = 22, 
					MobileOnly = true,	
					Draggable = true,	
					CustomColor = {60, 60, 60}, 
					Callback = function()	
						local setAdvancedButtonsVisible = SetAdvancedButtonsVisible 
						flag23 = not flag23 
						local v1 = flag23 
						setAdvancedButtonsVisible(v1)	
 
						if v1 then 
							ButtonFloat1:SetColor(80, 200, 120) 
						else	
							ButtonFloat1:SetColor(60, 60, 60) 
						end 
					end,	
				}	
			) 
			ButtonFloat1:Hide() 
			ButtonFloat2 = MainTab:CreateButtonFloat( 
				{	
					Name = "🎯",	
					Width = 44, 
					Height = 44, 
					X = 0.5,	
					Y = 0.18, 
					CornerRadius = 22,	
					MobileOnly = true, 
					Draggable = true,	
					CustomColor = {220, 150, 40},	
					Callback = function() 
						ResetCameraView() 
					end, 
				} 
			)	
			ButtonFloat2:Hide() 
		end	
	
	local func29 
	
	func29, CreateMobileFreecamPanel = 
		function()	
			local zero = Vector3.zero	
 
			if UserInputService4.TouchEnabled then	
				local v1 = func22() 
				local Z = v1.Z 
				local X = v1.X 
	
				if tbl9.Forward then 
					Z = Z - 1 
				end 
	
				if tbl9.Back then 
					Z = Z + 1 
				end	
	
				if tbl9.Left then 
					X = X - 1 
				end 
	
				if tbl9.Right then	
					X = X + 1 
				end 
	
				if X ~= 0 or Z ~= 0 then 
					local LookVector = CurrentCamera.CFrame.LookVector	
					zero = zero + (CurrentCamera.CFrame.RightVector * X + LookVector * -Z) 
				end	
			else	
				if tbl6[Enum.KeyCode.W] then 
					zero = zero + Vector3.new(0, 0, -1) 
				end 
 
				if tbl6[Enum.KeyCode.S] then	
					zero = zero + Vector3.new(0, 0, 1) 
				end	
	
				if tbl6[Enum.KeyCode.A] then 
					zero = zero + Vector3.new(-1, 0, 0)	
				end 
	
				if tbl6[Enum.KeyCode.D] then	
					zero = zero + Vector3.new(1, 0, 0) 
				end	
			end 
 
			if tbl6[Enum.KeyCode.E] or tbl7.Up then 
				zero = zero + Vector3.new(0, 1, 0)	
			end 
 
			if tbl6[Enum.KeyCode.Q] or tbl7.Down then 
				zero = zero + Vector3.new(0, -1, 0)	
			end 
 
			return zero	
		end,	
		func28 
 
	CalculateMoveVector = func29 
	local connection6	
	
	function EnableFreecam() 
		if flag21 then 
			return	
		end 
	
		local workspaceRef = workspace 
		flag21 = true	
		CurrentCamera = workspaceRef.CurrentCamera or CurrentCamera	
		CurrentCamera.CameraType = Enum.CameraType.Scriptable 
		vector3 = CurrentCamera.CFrame.Position 
		local _, v1 = CurrentCamera.CFrame:ToOrientation() 
		local v2 = math.asin(-CurrentCamera.CFrame.LookVector.Y) 
		vector2 = Vector2.new(v2, v1)	
		num10 = 0 
		tbl8.Left = false	
		tbl8.Right = false	
		local enum = Enum 
		tbl6[enum.KeyCode.Z] = false	
		tbl6[enum.KeyCode.X] = false 
		UserInputService4.MouseBehavior = enum.MouseBehavior.LockCenter	
		UserInputService4.MouseIconEnabled = false	
		func24() 
	
		if UserInputService4.TouchEnabled then 
			CreateTouchGui() 
			CreateMobileFreecamPanel() 
			ButtonFloat:Show()	
			ButtonFloat1:Show() 
		end 
 
		connection6 = RunService3.RenderStepped:Connect(function(deltaTime)	
			if not flag21 or not CurrentCamera then 
				return 
			end	
	
			if not UserInputService4.TouchEnabled then 
				local MouseDelta = UserInputService4:GetMouseDelta() 
				vector2 = vector2 + Vector2.new(-MouseDelta.Y, -MouseDelta.X) * num12 
				vector2 = Vector2.new(math.clamp(vector2.X, -math.pi / 2, math.pi / 2), vector2.Y)	
			end	
 
			local v1 = tbl8.Right or tbl6[Enum.KeyCode.X] 
	
			if tbl8.Left or tbl6[Enum.KeyCode.Z] then 
				num10 = num10 + 3 * deltaTime	
			end 
	
			if v1 then	
				num10 = num10 - 3 * deltaTime 
			end 
 
			local v2 = CFrame.Angles(0, vector2.Y, 0) 
			local v3 = CFrame.Angles(vector2.X, 0, 0)	
			local v4 = CFrame.Angles(0, 0, num10) 
			local v5 = CalculateMoveVector()	
	
			if v5.Magnitude > 0 then 
				local v6	
 
				if UserInputService4.TouchEnabled then	
					v6 = v5.Unit * num11	
				else 
					v6 = v2:VectorToWorldSpace(v5.Unit) * num11	
				end 
 
				vector3 = vector3 + v6 * deltaTime 
			end	
 
			CurrentCamera.CFrame = CFrame.new(vector3) * v2 * v3 * v4 
		end) 
	end	
 
	local InputBegan, func30 
	
	InputBegan, DisableFreecam, func30 =	
		UserInputService4.InputBegan, 
		function() 
			if not flag21 then 
				return	
			end	
 
			flag21 = false 
	
			if connection6 then 
				connection6:Disconnect()	
				connection6 = nil 
			end	
	
			local enum = Enum 
			CurrentCamera.CameraType = enum.CameraType.Custom 
			UserInputService4.MouseBehavior = enum.MouseBehavior.Default 
			UserInputService4.MouseIconEnabled = true 
			UnfreezeCharacter()	
			RemoveTouchGui() 
			tbl6 = {}	
			tbl8.Left = false	
			tbl8.Right = false 
	
			if UserInputService4.TouchEnabled then 
				if ButtonFloat then	
					ButtonFloat:Hide()	
				end 
	
				if ButtonFloat1 then 
					ButtonFloat1:Hide() 
				end 
	
				if ButtonFloat2 then 
					ButtonFloat2:Hide() 
				end 
	
				flag23 = false 
 
				if flag24 then	
					local function func()	
						StarterGui:SetCoreGuiEnabled(Enum.CoreGuiType.All, true) 
					end 
 
					flag24 = false	
					pcall(func)	
				end 
			end 
	
			local Character = LocalPlayer8.Character 
	
			if Character then 
				local Humanoid = Character:FindFirstChildOfClass("Humanoid")	
				if Humanoid then	
					CurrentCamera.CameraSubject = Humanoid 
				end 
			end 
		end, 
		function(arg1, arg2)	
			if not arg2 and flag21 then 
				local KeyCode = arg1.KeyCode	
	
				if 
					KeyCode == Enum.KeyCode.W	
						or KeyCode == Enum.KeyCode.A 
						or KeyCode == Enum.KeyCode.S	
						or KeyCode == Enum.KeyCode.D	
						or KeyCode == Enum.KeyCode.E 
						or KeyCode == Enum.KeyCode.Q	
						or KeyCode == Enum.KeyCode.Z 
						or KeyCode == Enum.KeyCode.X 
				then 
					tbl6[KeyCode] = true	
				end 
 
				if KeyCode == Enum.KeyCode.R then 
					ResetCameraView()	
				end 
			end 
		end	
	
	InputBegan:Connect(func30) 
	UserInputService4.InputEnded:Connect(function(input) 
		if flag21 then 
			local KeyCode = input.KeyCode	
			if	
				KeyCode == Enum.KeyCode.W 
					or KeyCode == Enum.KeyCode.A 
					or KeyCode == Enum.KeyCode.S	
					or KeyCode == Enum.KeyCode.D 
					or KeyCode == Enum.KeyCode.E	
					or KeyCode == Enum.KeyCode.Q 
					or KeyCode == Enum.KeyCode.Z	
					or KeyCode == Enum.KeyCode.X	
			then 
				tbl6[KeyCode] = false 
			end 
		end 
	end)	
	UserInputService4.TouchMoved:Connect(function(arg1, arg2) 
		if flag21 and not arg2 then	
			if Position2 then	
				local vector21 = Vector2 
				local v1 = arg1.Position - Position2	
				local new = vector21.new 
				local Y = v1.Y	
				local X = v1.X	
				local v2 = vector2 + new(-Y, -X) * num12 * 0.1 
				local vector22 = Vector2	
				vector2 = v2 
				vector2 = vector22.new(math.clamp(vector2.X, -math.pi / 2, math.pi / 2), vector2.Y) 
			end 
			Position2 = arg1.Position	
		end 
	end) 
	UserInputService4.TouchEnded:Connect(function(_, arg2) 
		if not arg2 then	
			Position2 = nil 
		end 
	end)	
	MainTab:CreateToggle(	
		{ 
			Name = "Camara libre", 
			CurrentValue = false, 
			Flag = "CamaraL",	
			Callback = function(value)	
				flag22 = value 
				if value then 
					EnableFreecam()	
				else 
					DisableFreecam()	
				end 
			end,	
		}	
	) 
	MainTab:CreateKeybind( 
		{ 
			Name = "Bind Camara Libre", 
			CurrentKeybind = "P",	
			HoldToInteract = false, 
			Flag = "CamaraLKeybind",	
			Callback = function()	
				if flag22 then 
					if flag21 then	
						DisableFreecam() 
					else	
						EnableFreecam()	
					end 
				end	
			end, 
		} 
	) 
	MainTab:CreateSlider(	
		{ 
			Name = "Sensibilidad de cámara", 
			Range = {0.001, 0.049}, 
			Increment = 0.001,	
			Suffix = "Sensibilidad", 
			CurrentValue = num12, 
			Flag = "CameraSensitivity",	
			Callback = function(value)	
				num12 = value 
			end, 
		} 
	)	
	MainTab:CreateSlider(	
		{ 
			Name = "Velocidad de camara", 
			Range = {0.1, 100},	
			Increment = 0.1, 
			Suffix = "Velocidad",	
			CurrentValue = num11, 
			Flag = "speed",	
			Callback = function(value)	
				num11 = value 
			end, 
		} 
	) 
	local tbl10 = {}	
	local mainTab9 
	
	mainTab9, ToggleXray =	
		MainTab, 
		function(arg1)	
			for _, descendant in pairs(workspace:GetDescendants()) do 
				if descendant:IsA("BasePart") then	
					if not descendant:IsA("Model") or not descendant:FindFirstChild("Humanoid") then	
						if not descendant:IsA("Part") or descendant.Name ~= "SpawnLocation" then 
							if	
								not (descendant.Parent 
									and descendant.Parent:FindFirstChild("HumanoidRootPart")) 
							then 
								if arg1 then	
									if tbl10[descendant] == nil then 
										tbl10[descendant] = descendant.Transparency 
									end 
									descendant.Transparency = 0.8	
								elseif tbl10[descendant] ~= nil then 
									descendant.Transparency = tbl10[descendant] 
									tbl10[descendant] = nil	
								end	
							end 
						end 
					end 
				end	
			end	
		end 
 
	Toggle2 = mainTab9:CreateToggle(	
		{ 
			Name = "Xray",	
			CurrentValue = false, 
			Callback = function(value)	
				ToggleXray(value)	
			end, 
		} 
	) 
end 
	
do 
	local gameRef5	
	gameRef5, XrayToggle = game, Toggle2	
	local LocalPlayer9 = gameRef5:GetService("Players").LocalPlayer 
	local RunService4 = game:GetService("RunService")	
	getgenv().AnchoredStatus = false 
	local connection7	
	local mainTab10	
 
	mainTab10, setAnchored =	
		MainTab, 
		function(anchored) 
			local Character = LocalPlayer9.Character 
			if Character then	
				for _, descendant in ipairs(Character:GetDescendants()) do 
					if descendant:IsA("BasePart") then 
						descendant.Anchored = anchored 
					end	
				end 
			end 
		end	
	
	mainTab10:CreateToggle( 
		{ 
			Name = "Anclar Personaje", 
			CurrentValue = false,	
			Flag = "AnchorToggle",	
			Callback = function(value) 
				getgenv().AnchoredStatus = value 
				if value then	
					setAnchored(true) 
					connection7 = RunService4.Heartbeat:Connect(function()	
						if getgenv().AnchoredStatus then 
							setAnchored(true)	
						end	
					end) 
				else 
					setAnchored(false) 
					if connection7 then 
						connection7:Disconnect()	
						connection7 = nil 
					end	
				end	
			end, 
		}	
	) 
	local tbl11 = {}	
	tbl11.Brightness = nil	
	tbl11.ExposureCompensation = nil 
	tbl11.ClockTime = nil	
	tbl11.Sky = nil 
	tbl11.Effects = {} 
 
	local function func31()	
		tbl11.Brightness = Lighting.Brightness 
		tbl11.ExposureCompensation = Lighting.ExposureCompensation 
		tbl11.ClockTime = Lighting.ClockTime 
		tbl11.Effects = {}	
 
		for _, child in ipairs(Lighting:GetChildren()) do 
			if child:IsA("PostEffect") then	
				table.insert(tbl11.Effects, child:Clone())	
			elseif child:IsA("Sky") then 
				tbl11.Sky = child:Clone() 
			end 
		end	
	end	
 
	local function func32() 
		for _, child in ipairs(Lighting:GetChildren()) do	
			if child:IsA("PostEffect") or child:IsA("Sky") then 
				child:Destroy()	
			end 
		end	
	
		Lighting.Brightness = tbl11.Brightness 
		Lighting.ExposureCompensation = tbl11.ExposureCompensation 
		Lighting.ClockTime = tbl11.ClockTime 
 
		if tbl11.Sky then	
			tbl11.Sky.Parent = Lighting 
		end	
	
		for _, effect in ipairs(tbl11.Effects) do 
			if effect.Parent == nil then	
				effect.Parent = Lighting 
			end	
		end	
	end 
	
	local function func33() 
		local sky = Instance.new("Sky") 
		local bloomEffect = Instance.new("BloomEffect") 
		local blurEffect = Instance.new("BlurEffect")	
		local colorCorrectionEffect = Instance.new("ColorCorrectionEffect") 
		local sunRaysEffect = Instance.new("SunRaysEffect") 
		Lighting.Brightness = 2.25 
		Lighting.ExposureCompensation = 0.1	
		Lighting.ClockTime = 17.55 
		sky.SkyboxBk = "http://www.roblox.com/asset/?id=144933338" 
		sky.SkyboxDn = "http://www.roblox.com/asset/?id=144931530"	
		sky.SkyboxFt = "http://www.roblox.com/asset/?id=144933262"	
		sky.SkyboxLf = "http://www.roblox.com/asset/?id=144933244" 
		sky.SkyboxRt = "http://www.roblox.com/asset/?id=144933299" 
		sky.SkyboxUp = "http://www.roblox.com/asset/?id=144931564" 
		sky.StarCount = 5000	
		sky.SunAngularSize = 5	
		sky.Parent = Lighting 
		bloomEffect.Intensity = 0.3 
		bloomEffect.Size = 10	
		bloomEffect.Threshold = 0.8 
		bloomEffect.Parent = Lighting	
		blurEffect.Size = 5 
		blurEffect.Parent = Lighting	
		colorCorrectionEffect.Brightness = 0	
		colorCorrectionEffect.Contrast = 0.1 
		colorCorrectionEffect.Saturation = 0.25 
		colorCorrectionEffect.TintColor = Color3.fromRGB(255, 255, 255) 
		colorCorrectionEffect.Parent = Lighting 
		sunRaysEffect.Intensity = 0.1	
		sunRaysEffect.Spread = 0.8 
		sunRaysEffect.Parent = Lighting	
	end	
 
	local flag25 = false	
	toggleShader = MainTab:CreateToggle( 
		{	
			Name = "Shader",	
			Callback = function() 
				flag25 = not flag25	
				if flag25 then 
					func31() 
					func33() 
				else	
					func32() 
				end 
			end, 
		}	
	) 
	local Lighting1 = game:GetService("Lighting") 
	local ClockTime = Lighting1.ClockTime	
	local clockTime = ClockTime	
	local flag26 = false 
	MainTab:CreateToggle( 
		{ 
			Name = "Activar hora personalizada",	
			CurrentValue = false,	
			Callback = function(value) 
				flag26 = value 
				if value then	
					Lighting1.ClockTime = clockTime 
				else	
					Lighting1.ClockTime = ClockTime 
				end	
			end,	
		} 
	) 
	MainTab:CreateSlider( 
		{ 
			Name = "Hora del juego",	
			Range = {0, 24}, 
			Increment = 0.1,	
			Suffix = "h",	
			CurrentValue = ClockTime, 
			Callback = function(value)	
				clockTime = value 
				if flag26 then	
					Lighting1.ClockTime = value	
				end 
			end,	
		} 
	) 
 
	if not _G.MainSegundaCargado then	
		_G.MainSegundaCargado = true 
		loadstring( 
			game:HttpGet( 
				"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Main%20segunda%20parte"	
			) 
		)() 
	end	
	
	_G.Window = Window 
	loadstring( 
		game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Jugadores") 
	)()	
	loadstring(	
		game:HttpGet( 
			"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Script%20y%20de%20juegos" 
		)	
	)() 
	loadstring(	
		game:HttpGet( 
			"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Animaciones"	
		)	
	)() 
	local aimbotTab = Window:CreateTab("Aimbot", nil) 
	_G.AimbotTab = aimbotTab 
	local flag27 = false 
	local flag28 = false	
	aimbotTab:CreateButton( 
		{	
			Name = "Cargar Aimbot Nuevo -Pc",	
			Callback = function() 
				if flag27 then	
					return 
				end	
	
				flag27 = true 
				pcall(function()	
					loadstring( 
						game:HttpGet( 
							"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Mouse%20Aimbot" 
						)	
					)() 
				end) 
			end, 
		}	
	) 
	aimbotTab:CreateButton( 
		{	
			Name = "Cargar Aimbot Antiguo -Celular/PC",	
			Callback = function() 
				if flag28 then 
					return 
				end	
	
				local pcallRef = pcall 
				flag28 = true 
				pcallRef(function()	
					loadstring( 
						game:HttpGet(	
							"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Aimbot%20Antiguo" 
						)	
					)()	
				end) 
			end, 
		} 
	) 
	aimbotTab:CreateButton(	
		{ 
			Name = "Cargar Aimbot NPCs",	
			Callback = function()	
				if flag28 then 
					return	
				end 
	
				local pcallRef = pcall	
 
				local function func()	
					loadstring( 
						game:HttpGet( 
							"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/aimnpc" 
						)	
					)() 
				end 
 
				flag28 = true	
				pcallRef(func) 
			end, 
		}	
	)	
	local voiceChatTab = Window:CreateTab("Voice Chat") 
	voiceChatTab:CreateSection("Voice Chat Tools") 
	voiceChatTab:CreateParagraph( 
		{	
			Title = "VC Bypass",	
			Content = "Esto te permite decir lo que quieras sin que te baneen el Voice Chat" 
		} 
	)	
	local tbl12 = {} 
	tbl12.mode = nil	
	tbl12.muted = false 
	tbl12.executed = false	
	tbl12.micBtnFloat = nil	
	tbl12.showMicToggle = true 
 
	local function func34() 
		local ok, result = pcall(function() 
			local TopBarApp = game:GetService("CoreGui"):WaitForChild("TopBarApp", 5)	
			local v1 = TopBarApp and TopBarApp:WaitForChild("TopBarApp", 5) 
			local v2 = v1 and v1:WaitForChild("UnibarLeftFrame", 5)	
			local v3 = v2 and v2:WaitForChild("UnibarMenu", 5)	
			local v4 = v3 and v3:WaitForChild("2", 5) 
			local v5 = v4 and v4:WaitForChild("3", 5)	
			local v6 = v5 and v5:FindFirstChild("toggle_mic_mute", true) 
	
			if not v6 then	
				return false 
			end	
 
			local v7 = 
				v6:WaitForChild("IntegrationIconFrame", 5):WaitForChild("IntegrationIcon", 5)["1"] 
	
			repeat 
				task.wait(1) 
			until v7.Image ~= "rbxasset://textures/ui/VoiceChat/MicLight/Muted.png" 
	
			return true 
		end) 
		return ok and result	
	end	
 
	local function func35() 
		if not tbl12.micBtnFloat then 
			return	
		end	
		if tbl12.muted then 
			pcall(function() 
				tbl12.micBtnFloat:SetColor(200, 50, 50)	
			end) 
		else	
			pcall(function() 
				tbl12.micBtnFloat:SetColor(60, 180, 90)	
			end)	
		end 
	end 
 
	local tbl13 = {} 
	
	local function func36() 
		if tbl12.micBtnFloat then	
			pcall(function()	
				tbl12.micBtnFloat:Show() 
			end)	
			func35() 
			return	
		end	
 
		tbl12.micBtnFloat = voiceChatTab:CreateButtonFloat(	
			{ 
				Name = "🎤", 
				Width = 56, 
				Height = 56,	
				X = 0.92, 
				Y = 0.15, 
				CornerRadius = 28, 
				Draggable = true,	
				CustomColor = tbl12.muted and {200, 50, 50} or {60, 180, 90}, 
				Callback = function() 
					if not tbl12.executed then	
						return	
					end 
 
					tbl12.muted = not tbl12.muted 
					pcall(function()	
						cloneref(game:GetService("VoiceChatInternal")):PublishPause(tbl12.muted)	
					end) 
					func35() 
					local v1 = tbl12.muted and "Mic muteado" or "Mic desmuteado"	
					local str = "VC Bypasser" 
					local num = 2	
					pcall(function() 
						module:Notify({Title = str, Content = v1, Duration = num or 4})	
					end)	
				end, 
			} 
		) 
		func35() 
	end	
 
	tbl13.Name = "Botón Mutear/desmutear"	
	tbl13.CurrentValue = true	
	tbl13.Flag = "vcbShowMicFloat" 
	
	function tbl13.Callback(showMicToggle) 
		tbl12.showMicToggle = showMicToggle	
	
		if not tbl12.executed then 
			return	
		end 
 
		if showMicToggle then 
			func36()	
		elseif tbl12.micBtnFloat then 
			pcall(function() 
				tbl12.micBtnFloat:Hide() 
			end)	
		end 
	end 
	
	voiceChatTab:CreateToggle(tbl13)	
 
	local function func37() 
		local v1 = cloneref(game:GetService("VoiceChatService")) 
		local v2 = cloneref(game:GetService("VoiceChatInternal"))	
		local getconnectionsRef = getconnections	
		local str = "VC Bypasser" 
		local str1 = "Desmuteá tu mic para continuar..." 
		local v4	
		pcall(function() 
			module:Notify({Title = str, Content = str1, Duration = v4 or 4})	
		end) 
		pcall(func34)	
		v1:leaveVoice()	
		task.wait(3) 
		local v3 = getconnectionsRef(v2.StateChanged) 
 
		for i = 7, #v3 do 
			v3[i]:Disable()	
		end 
	
		task.wait(3)	
		v1:joinVoice() 
		v2:PublishPause(tbl12.muted)	
 
		if tbl12.showMicToggle then	
			func36()	
		end 
	end	
 
	local tbl14 = {} 
 
	local function func38()	
		local v1 = 
			cloneref 
				or function(arg1) 
					return arg1	
				end 
		local v2 = v1(game:GetService("VoiceChatService")) 
		local v3 = v1(game:GetService("VoiceChatInternal"))	
		local v4 = v1(game:GetService("CoreGui"))	
		local PlayerGui = game:GetService("Players").LocalPlayer:WaitForChild("PlayerGui") 
		local v5 = getconnections and getconnections 
		local v6 = gethui and gethui 
		local str = "rbxasset://textures/ui/VoiceChat/MicLight/Talking0.png"	
		local v9	
		local IntegrationIconFrame 
		local IntegrationIcon 
		local v10	
 
		local function func()	
			for _, descendant in ipairs(v4:GetDescendants()) do 
				if descendant.Name == "toggle_mic_mute" then	
					v9 = descendant	
				elseif descendant.Name == "RedVoiceDot" and descendant:IsA("GuiObject") then 
					v10 = descendant 
				end 
			end 
			if v9 then	
				IntegrationIconFrame = v9:FindFirstChild("IntegrationIconFrame", true) 
				if IntegrationIconFrame then	
					IntegrationIcon = IntegrationIconFrame:FindFirstChild("IntegrationIcon", true)	
				end 
			end	
		end 
	
		func()	
 
		if not v9 then	
			task.spawn(function() 
				v2:joinVoice() 
			end) 
			task.wait(1.5)	
			func() 
		end 
 
		local str1 = "VC Bypasser"	
		local str2 = "Desmuteá para continuar." 
		local v11 
		pcall(function()	
			module:Notify({Title = str1, Content = str2, Duration = v11 or 4})	
		end) 
		local flag = false 
 
		while not flag do	
			local Image	
 
			if IntegrationIcon and IntegrationIcon:FindFirstChild("1") then 
				Image = IntegrationIcon["1"].Image	
			else 
				Image = nil	
			end 
	
			if	
				Image 
					and Image ~= "rbxasset://textures/ui/VoiceChat/MicLight/Muted.png" 
					and Image ~= "" 
			then 
				flag = true	
				str = Image 
			end	
	
			if not flag then 
				task.wait(0.5)	
			end 
		end	
	
		task.wait(1) 
		task.spawn(function()	
			v2:leaveVoice() 
		end) 
		task.wait(2) 
	
		if v5 then 
			task.spawn(function() 
				local v1 = v5(v3.StateChanged) 
				for i, v2 in ipairs(v1) do	
					if i >= 7 and v2 then 
						v2:Disable() 
					end	
				end	
			end) 
		end 
 
		task.wait(2)	
		task.spawn(function()	
			v2:joinVoice() 
		end) 
		task.wait(1)	
		func() 
	
		if v9 then 
			task.spawn(function()	
				for _, descendant in ipairs(v9:GetDescendants()) do	
					if descendant:IsA("ImageLabel") or descendant:IsA("ImageButton") then 
						descendant.ImageTransparency = 1 
					elseif descendant:IsA("TextLabel") or descendant:IsA("TextButton") then 
						descendant.TextTransparency = 1 
					end	
				end 
			end)	
		end	
 
		local v7 = v6 and v6() or v4 or PlayerGui	
		local CustomVoiceController = v7:FindFirstChild("CustomVoiceController") 
	
		if CustomVoiceController then	
			CustomVoiceController:Destroy() 
		end	
 
		local customVoiceController = Instance.new("ScreenGui") 
		customVoiceController.Name = "CustomVoiceController" 
		customVoiceController.ResetOnSpawn = false	
		customVoiceController.IgnoreGuiInset = true 
		customVoiceController.DisplayOrder = 999999 
		customVoiceController.ZIndexBehavior = Enum.ZIndexBehavior.Sibling 
		customVoiceController.Parent = v7	
		local micHitArea = Instance.new("TextButton") 
		micHitArea.Name = "MicHitArea" 
		micHitArea.Size = UDim2.new(0, 35, 0, 35)	
		micHitArea.Position = UDim2.new(0, 164, 0, 17)	
		micHitArea.BackgroundTransparency = 1 
		micHitArea.Text = "" 
		micHitArea.Active = true 
		micHitArea.ZIndex = 10000	
		micHitArea.Parent = customVoiceController	
		local micIcon = Instance.new("ImageLabel") 
		micIcon.Name = "MicIcon" 
		micIcon.Size = UDim2.new(1, 0, 1, 0)	
		micIcon.BackgroundTransparency = 1 
		micIcon.Image = "rbxasset://textures/ui/VoiceChat/MicLight/Muted.png"	
		micIcon.ScaleType = Enum.ScaleType.Fit 
		micIcon.ZIndex = 10001	
		micIcon.Parent = micHitArea	
		local flag1 = false 
		pcall(function() 
			flag1 = v3:IsPublishPaused() 
		end) 
		local MouseButton1Click = micHitArea.MouseButton1Click	
 
		local function func1(arg1)	
			micIcon.Image = arg1 and "rbxasset://textures/ui/VoiceChat/MicLight/Muted.png" or str	
 
			if v10 and v10.Parent then	
				v10.Visible = not arg1 
			end	
	
			task.spawn(function() 
				v3:PublishPause(arg1)	
			end) 
		end 
 
		MouseButton1Click:Connect(function()	
			flag1 = not flag1 
			local v1 = flag1 
			func1(v1) 
			tbl12.muted = v1	
		end) 
 
		function _G._nvVcb2SetMuted(arg1)	
			flag1 = arg1	
			func1(arg1) 
		end 
 
		func1(true)	
		flag1 = true	
		local v8 = (function() 
			if not IntegrationIcon or not IntegrationIcon.Parent then 
				func()	
			end 
	
			if IntegrationIcon and IntegrationIcon.AbsolutePosition.X > 50 then 
				return IntegrationIcon.AbsolutePosition, IntegrationIcon.AbsoluteSize	
			end	
 
			if v9 and v9.AbsolutePosition.X > 50 then 
				return v9.AbsolutePosition, v9.AbsoluteSize 
			end 
		end)()	
 
		if v8 and v8.X > 0 and v8.Y >= 0 then	
			micHitArea.Position = UDim2.new(0, v8.X + 14, 0, v8.Y + 13)	
			micHitArea.Size = UDim2.new(0, 35, 0, 35) 
		end	
 
		if v10 and v10:IsA("GuiObject") then	
			v10.Visible = not flag1	
		end 
	
		v3.StateChanged:Connect(function() 
			pcall(function() 
				flag1 = v3:IsPublishPaused() 
			end)	
			if v10 and v10.Parent then 
				v10.Visible = not flag1 
			end 
		end)	
 
		if tbl12.showMicToggle then 
			func36()	
		end	
	end 
 
	tbl14.Name = "Activar VC Bypass V1" 
	
	function tbl14.Callback()	
		if tbl12.mode then 
			local v1 = "Ya hay un bypass activo (" .. tbl12.mode .. "). Rejoin para cambiar." 
			local str = "VC Bypasser"	
			local num = 4 
			pcall(function()	
				module:Notify({Title = str, Content = v1, Duration = num or 4}) 
			end)	
			return	
		end 
 
		tbl12.mode = "v1" 
		task.spawn(function() 
			local ok, result = pcall(func37)	
			if ok then 
				tbl12.executed = true	
				local str = "VC Bypasser"	
				local str1 = "Bypass V1 activo. Usá el botón flotante 🎤." 
				local num = 5	
				pcall(function() 
					module:Notify({Title = str, Content = str1, Duration = num or 4})	
				end)	
			else 
				tbl12.mode = nil	
				local v1 = "Falló V1: " .. tostring(result) 
				local str2 = "VC Bypasser" 
				local num1 = 5 
				pcall(function()	
					module:Notify({Title = str2, Content = v1, Duration = num1 or 4}) 
				end) 
			end 
		end)	
	end 
 
	voiceChatTab:CreateButton(tbl14)	
	voiceChatTab:CreateButton(	
		{ 
			Name = "Activar VC Bypass V2", 
			Callback = function() 
				if tbl12.mode then	
					local v1 =	
						"Ya hay un bypass activo (" .. tbl12.mode .. "). Rejoin para cambiar." 
					local str = "VC Bypasser" 
					local num = 4	
					pcall(function() 
						module:Notify({Title = str, Content = v1, Duration = num or 4})	
					end) 
					return	
				end	
 
				tbl12.mode = "v2" 
				task.spawn(function() 
					local ok, result = pcall(func38) 
					if ok then	
						tbl12.executed = true 
						local str = "VC Bypasser"	
						local str1 = "Bypass V2 activo. Usá el icono de mic en la topbar."	
						local num = 5 
						pcall(function()	
							module:Notify({Title = str, Content = str1, Duration = num or 4}) 
						end)	
					else	
						tbl12.mode = nil 
						local v1 = "Falló V2: " .. tostring(result)	
						local str2 = "VC Bypasser" 
						local num1 = 5 
						pcall(function() 
							module:Notify({Title = str2, Content = v1, Duration = num1 or 4})	
						end) 
					end 
				end) 
			end,	
		} 
	) 
	voiceChatTab:CreateSection("Info")	
	voiceChatTab:CreateParagraph(	
		{ 
			Title = "Instrucciones", 
			Content = "1) Unmuteá tu micrófono. 2) Tocá 'Activar VC Bypass V1' o 'V2'. 3) Hablá 5 segundos cuando te lo pida. 4) El toggle 'Mostrar botón flotante' está siempre visible y ON por defecto; el botón aparece solo cuando hay bypass activo. 5) El botón cambia de verde (hablando) a rojo (muteado) y es arrastrable. No funciona en Xeno ni Solara." 
		}	
	)	
 
	local tbl15 = { 
		P = game:GetService("Players"),	
		U = game:GetService("UserInputService"), 
		L = game:GetService("Players").LocalPlayer,	
		S = {}, 
		G = {},	
		R = {},	
		C = {}, 
		E = false, 
		Active = false, 
		Rows = {} 
	}	
 
	tbl15.PG = tbl15.L:WaitForChild("PlayerGui")	
	
	function tbl15.make(className, arg2, parent) 
		local instance = Instance.new(className)	
 
		for k, v1 in pairs(arg2) do	
			instance[k] = v1	
		end 
	
		instance.Parent = parent 
		return instance 
	end 
	
	function tbl15.restore(player) 
		for _, v1 in ipairs(tbl15.R[player.UserId] or {}) do 
			pcall(function() 
				v1:Destroy()	
			end) 
		end 
		tbl15.R[player.UserId] = nil	
	end	
 
	function tbl15.input(player) 
		local ipairsRef = ipairs 
		local tbl = {}	
		tbl[2], tbl[1] = player, player.Character	
 
		for _, v1 in ipairsRef(tbl) do 
			if v1 then	
				for _, descendant in ipairs(v1:GetDescendants()) do 
					if descendant:IsA("AudioDeviceInput") then	
						return descendant 
					end	
				end	
			end 
		end 
	end 
 
	function tbl15.updateStatus()	
		if not tbl15.Status or not tbl15.Status.Parent then 
			return	
		end	
 
		local num = 0	
 
		for _, v1 in pairs(tbl15.S) do	
			if v1 then	
				num = num + 1 
			end	
		end 
 
		if not tbl15.Active then 
			tbl15.Status.Text = "ESTADO: INACTIVO"	
			tbl15.Status.TextColor3 = Color3.fromRGB(145, 155, 180) 
		elseif num == 0 then 
			tbl15.Status.Text = "ESTADO: EN ESPERA" 
			tbl15.Status.TextColor3 = Color3.fromRGB(220, 180, 90)	
		else 
			tbl15.Status.Text = "JUGADORES SELECCIONADOS: " .. num 
			tbl15.Status.TextColor3 = Color3.fromRGB(100, 200, 145)	
		end	
	end 
 
	function tbl15.apply(player) 
		tbl15.restore(player)	
	
		if not tbl15.Active or not tbl15.S[player.UserId] or (tbl15.G[player.UserId] or 1) <= 1 then 
			tbl15.updateStatus() 
			return	
		end 
	
		local v1 = tbl15.input(player) 
	
		if not v1 then	
			return 
		end 
 
		local ok, result = pcall(function() 
			local folder = Instance.new("Folder")	
			folder.Name = "VCBooster_" .. player.UserId 
			folder.Parent = tbl15.PG	
			local audioFader = Instance.new("AudioFader")	
			audioFader.Volume = tbl15.G[player.UserId] 
			audioFader.Parent = folder	
			local audioDeviceOutput = Instance.new("AudioDeviceOutput") 
			audioDeviceOutput.Player = tbl15.L	
			audioDeviceOutput.Parent = folder	
			local wire = Instance.new("Wire") 
			wire.SourceInstance = v1	
			wire.TargetInstance = audioFader 
			wire.Parent = folder 
			local wire1 = Instance.new("Wire") 
			wire1.SourceInstance = audioFader	
			wire1.TargetInstance = audioDeviceOutput 
			wire1.Parent = folder 
			return {folder, audioFader, audioDeviceOutput, wire, wire1} 
		end)	
 
		if ok then 
			tbl15.R[player.UserId] = result	
		end	
 
		tbl15.updateStatus() 
	end 
	
	function tbl15.setActive(active)	
		tbl15.Active = active 
 
		if tbl15.Power then	
			tbl15.Power.Text = active and "ON" or "OFF" 
			tbl15.Power.BackgroundColor3 =	
				active and Color3.fromRGB(45, 130, 90) or Color3.fromRGB(52, 60, 80) 
		end	
	
		if active then 
			for _, player in ipairs(tbl15.P:GetPlayers()) do 
				if tbl15.S[player.UserId] then 
					tbl15.apply(player) 
				end	
			end 
		else	
			for _, player1 in ipairs(tbl15.P:GetPlayers()) do	
				tbl15.restore(player1) 
			end	
		end 
	
		tbl15.updateStatus()	
	end 
	
	function tbl15.cleanup() 
		tbl15.Active = false 
		tbl15.E = false 
	
		for _, v1 in ipairs(tbl15.C) do 
			pcall(function() 
				v1:Disconnect() 
			end)	
		end 
 
		table.clear(tbl15.C)	
	
		for _, player in ipairs(tbl15.P:GetPlayers()) do 
			tbl15.restore(player) 
		end 
	
		if tbl15.GUI then	
			tbl15.GUI:Destroy() 
			tbl15.GUI = nil 
		end	
 
		tbl15.Main = nil	
		tbl15.Bubble = nil 
		tbl15.List = nil	
		tbl15.Search = nil	
		tbl15.Header = nil 
		tbl15.Status = nil 
		tbl15.Power = nil 
		tbl15.Min = nil 
		table.clear(tbl15.Rows)	
	end 
	
	function tbl15.build(arg1)	
		if not arg1 then 
			tbl15.cleanup()	
			return 
		end	
	
		if tbl15.GUI then 
			tbl15.GUI.Enabled = true	
 
			if tbl15.Main then 
				tbl15.Main.Visible = true 
			end	
 
			if tbl15.Bubble then 
				tbl15.Bubble.Visible = false 
			end	
 
			return 
		end	
	
		tbl15.E = true 
		tbl15.Active = false 
		tbl15.Rows = {} 
		tbl15.GUI = tbl15.make(	
			"ScreenGui",	
			{ 
				Name = "JmodsVCBooster", 
				ResetOnSpawn = false,	
				IgnoreGuiInset = true, 
				DisplayOrder = 900,	
				ZIndexBehavior = Enum.ZIndexBehavior.Sibling 
			},	
			tbl15.PG	
		) 
		tbl15.Main = tbl15.make( 
			"Frame", 
			{ 
				Size = UDim2.fromOffset(300, 365),	
				Position = UDim2.new(0.5, -150, 0.5, -182), 
				BackgroundColor3 = Color3.fromRGB(17, 20, 30),	
				BorderSizePixel = 0	
			}, 
			tbl15.GUI	
		) 
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 14)}, tbl15.Main)	
		tbl15.make(	
			"UIStroke", 
			{Color = Color3.fromRGB(70, 105, 220), Thickness = 1.3, Transparency = 0.2},	
			tbl15.Main 
		) 
		tbl15.Header = tbl15.make( 
			"Frame",	
			{ 
				Size = UDim2.new(1, 0, 0, 46), 
				BackgroundColor3 = Color3.fromRGB(27, 33, 51), 
				BorderSizePixel = 0	
			}, 
			tbl15.Main 
		)	
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 14)}, tbl15.Header)	
		tbl15.make( 
			"Frame", 
			{ 
				Position = UDim2.new(0, 0, 1, -8),	
				Size = UDim2.new(1, 0, 0, 8),	
				BackgroundColor3 = Color3.fromRGB(27, 33, 51), 
				BorderSizePixel = 0 
			},	
			tbl15.Header 
		)	
		local make = tbl15.make 
	
		local tbl = {	
			Position = UDim2.fromOffset(13, 5), 
			Size = UDim2.new(1, -120, 0, 22), 
			BackgroundTransparency = 1, 
			Text = "CONTROL DE VOLUMEN", 
			TextColor3 = Color3.fromRGB(240, 243, 255),	
			TextSize = 13 
		}	
	
		local enum = Enum 
		tbl.Font = enum.Font.GothamBold	
		tbl.TextXAlignment = enum.TextXAlignment.Left 
		make("TextLabel", tbl, tbl15.Header)	
		local make1 = tbl15.make	
 
		local tbl1 = {	
			Position = UDim2.fromOffset(14, 26), 
			Size = UDim2.new(1, -120, 0, 14), 
			BackgroundTransparency = 1, 
			Text = "AUDIO DE JUGADORES",	
			TextColor3 = Color3.fromRGB(140, 158, 200), 
			TextSize = 9 
		} 
	
		local enum1 = Enum 
		tbl1.Font = enum1.Font.GothamMedium 
		tbl1.TextXAlignment = enum1.TextXAlignment.Left	
		make1("TextLabel", tbl1, tbl15.Header)	
		tbl15.Power = tbl15.make( 
			"TextButton", 
			{ 
				Position = UDim2.new(1, -76, 0, 8),	
				Size = UDim2.fromOffset(31, 29),	
				BackgroundColor3 = Color3.fromRGB(52, 60, 80), 
				Text = "OFF", 
				TextColor3 = Color3.new(1, 1, 1),	
				TextSize = 9, 
				Font = Enum.Font.GothamBold,	
				BorderSizePixel = 0 
			},	
			tbl15.Header	
		) 
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 8)}, tbl15.Power) 
		tbl15.Min = tbl15.make( 
			"TextButton", 
			{	
				Position = UDim2.new(1, -39, 0, 8), 
				Size = UDim2.fromOffset(29, 29),	
				BackgroundColor3 = Color3.fromRGB(48, 58, 83),	
				Text = "-", 
				TextColor3 = Color3.new(1, 1, 1),	
				TextSize = 22, 
				Font = Enum.Font.GothamBold,	
				BorderSizePixel = 0	
			}, 
			tbl15.Header	
		) 
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 8)}, tbl15.Min) 
		tbl15.Power.Activated:Connect(function() 
			tbl15.setActive(not tbl15.Active)	
		end) 
		tbl15.Search = tbl15.make( 
			"TextBox", 
			{	
				Position = UDim2.fromOffset(10, 54), 
				Size = UDim2.new(1, -20, 0, 32), 
				BackgroundColor3 = Color3.fromRGB(30, 35, 50),	
				PlaceholderText = "Buscar jugador...",	
				Text = "", 
				TextColor3 = Color3.fromRGB(240, 243, 255), 
				PlaceholderColor3 = Color3.fromRGB(135, 145, 170), 
				TextSize = 12,	
				Font = Enum.Font.Gotham,	
				ClearTextOnFocus = false, 
				BorderSizePixel = 0 
			},	
			tbl15.Main 
		)	
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 9)}, tbl15.Search) 
		tbl15.make("UIPadding", {PaddingLeft = UDim.new(0, 10)}, tbl15.Search)	
		local make2 = tbl15.make	
 
		local tbl2 = { 
			Position = UDim2.fromOffset(12, 89), 
			Size = UDim2.new(1, -24, 0, 20), 
			BackgroundTransparency = 1,	
			Text = "ESTADO: INACTIVO", 
			TextColor3 = Color3.fromRGB(145, 155, 180),	
			TextSize = 10	
		} 
	
		local enum2 = Enum 
		tbl2.Font = enum2.Font.GothamBold	
		tbl2.TextXAlignment = enum2.TextXAlignment.Left	
		tbl15.Status = make2("TextLabel", tbl2, tbl15.Main) 
		local make3 = tbl15.make	
 
		local tbl3 = { 
			Position = UDim2.fromOffset(10, 113), 
			Size = UDim2.new(1, -20, 1, -123),	
			BackgroundColor3 = Color3.fromRGB(22, 26, 38), 
			BorderSizePixel = 0, 
			ScrollBarThickness = 3, 
			ScrollBarImageColor3 = Color3.fromRGB(90, 120, 220)	
		} 
 
		local enum3 = Enum	
		tbl3.AutomaticCanvasSize = enum3.AutomaticSize.Y	
		tbl3.CanvasSize = UDim2.new() 
		tbl15.List = make3("ScrollingFrame", tbl3, tbl15.Main) 
		tbl15.make("UICorner", {CornerRadius = UDim.new(0, 10)}, tbl15.List) 
		tbl15.make(	
			"UIPadding",	
			{ 
				PaddingTop = UDim.new(0, 6), 
				PaddingBottom = UDim.new(0, 6),	
				PaddingLeft = UDim.new(0, 6), 
				PaddingRight = UDim.new(0, 6)	
			}, 
			tbl15.List	
		)	
		tbl15.make( 
			"UIListLayout", 
			{Padding = UDim.new(0, 6), SortOrder = enum3.SortOrder.LayoutOrder}, 
			tbl15.List 
		)	
		tbl15.Bubble = tbl15.make( 
			"TextButton",	
			{	
				Name = "VCBoosterBubble", 
				Size = UDim2.fromOffset(44, 44),	
				Position = UDim2.new(1, -58, 0.5, -22), 
				BackgroundColor3 = Color3.fromRGB(37, 53, 91),	
				Text = "V",	
				TextColor3 = Color3.fromRGB(240, 245, 255), 
				TextSize = 14,	
				Font = Enum.Font.GothamBold, 
				Visible = false, 
				BorderSizePixel = 0 
			},	
			tbl15.GUI 
		) 
		tbl15.make("UICorner", {CornerRadius = UDim.new(1, 0)}, tbl15.Bubble) 
		tbl15.make(	
			"UIStroke", 
			{Color = Color3.fromRGB(105, 145, 255), Thickness = 1.5}, 
			tbl15.Bubble	
		)	
 
		local function func(arg1, arg2) 
			local flag 
			local Position	
			local Position1	
			arg2.InputBegan:Connect(function(input) 
				if 
					input.UserInputType == Enum.UserInputType.MouseButton1	
						or input.UserInputType == Enum.UserInputType.Touch 
				then	
					flag = true 
					Position = input.Position	
					Position1 = arg1.Position	
				end 
			end) 
			table.insert( 
				tbl15.C, 
				tbl15.U.InputChanged:Connect(function(input)	
					if 
						flag	
							and (input.UserInputType == Enum.UserInputType.MouseMovement	
								or input.UserInputType == Enum.UserInputType.Touch) 
					then	
						local v1 = input.Position - Position 
						local new = UDim2.new	
						local Scale = Position1.X.Scale	
						local X = v1.X 
						local Offset = Position1.X.Offset	
						local Y = Position1.Y 
						arg1.Position = new(Scale, Offset + X, Y.Scale, Position1.Y.Offset + v1.Y) 
					end 
				end)	
			) 
			table.insert( 
				tbl15.C, 
				tbl15.U.InputEnded:Connect(function(input)	
					if 
						input.UserInputType == Enum.UserInputType.MouseButton1 
							or input.UserInputType == Enum.UserInputType.Touch	
					then	
						flag = false 
					end 
				end) 
			)	
		end	
 
		local function func1(player) 
			if player == tbl15.L or not tbl15.E or tbl15.Rows[player.UserId] then	
				return 
			end	
 
			local v1 = tbl15.make(	
				"Frame",	
				{ 
					Size = UDim2.new(1, -2, 0, 76), 
					BackgroundColor3 = Color3.fromRGB(34, 40, 57), 
					BorderSizePixel = 0 
				},	
				tbl15.List 
			)	
			tbl15.make("UICorner", {CornerRadius = UDim.new(0, 9)}, v1)	
			tbl15.Rows[player.UserId] = v1 
			local v2 = tbl15.make(	
				"ImageLabel", 
				{	
					Position = UDim2.fromOffset(7, 8),	
					Size = UDim2.fromOffset(42, 42), 
					BackgroundColor3 = Color3.fromRGB(48, 58, 80),	
					Image = "", 
					ScaleType = Enum.ScaleType.Crop, 
					BorderSizePixel = 0 
				},	
				v1 
			) 
			tbl15.make("UICorner", {CornerRadius = UDim.new(0, 9)}, v2) 
			tbl15.make("UIStroke", {Color = Color3.fromRGB(75, 94, 140), Thickness = 1}, v2)	
			task.spawn(function() 
				local ok, result = pcall(function() 
					local enum = Enum	
					return	
						tbl15.P:GetUserThumbnailAsync( 
							player.UserId, 
							enum.ThumbnailType.HeadShot, 
							enum.ThumbnailSize.Size100x100	
						)	
				end) 
				if ok and v2.Parent and player.Parent == tbl15.P then 
					v2.Image = result	
				end 
			end)	
			local make = tbl15.make 
	
			local tbl = {	
				Position = UDim2.fromOffset(57, 7), 
				Size = UDim2.new(1, -105, 0, 19), 
				BackgroundTransparency = 1, 
				Text = player.DisplayName, 
				TextColor3 = Color3.fromRGB(242, 244, 255),	
				TextSize = 12 
			}	
	
			local enum = Enum 
			tbl.Font = enum.Font.GothamSemibold	
			tbl.TextXAlignment = enum.TextXAlignment.Left 
			tbl.TextTruncate = enum.TextTruncate.AtEnd	
			make("TextLabel", tbl, v1)	
			local make1 = tbl15.make 
	
			local tbl1 = { 
				Position = UDim2.fromOffset(57, 25), 
				Size = UDim2.new(1, -105, 0, 14), 
				BackgroundTransparency = 1,	
				Text = "@" .. player.Name, 
				TextColor3 = Color3.fromRGB(145, 157, 184), 
				TextSize = 10 
			}	
 
			local enum1 = Enum 
			tbl1.Font = enum1.Font.Gotham	
			tbl1.TextXAlignment = enum1.TextXAlignment.Left	
			tbl1.TextTruncate = enum1.TextTruncate.AtEnd 
			make1("TextLabel", tbl1, v1) 
			local v3 = tbl15.make( 
				"TextButton",	
				{	
					Position = UDim2.new(1, -34, 0, 10), 
					Size = UDim2.fromOffset(24, 24), 
					BackgroundColor3 = Color3.fromRGB(52, 60, 80),	
					Text = "", 
					TextColor3 = Color3.new(1, 1, 1),	
					TextSize = 15, 
					Font = Enum.Font.GothamBold,	
					BorderSizePixel = 0	
				}, 
				v1 
			) 
			tbl15.make("UICorner", {CornerRadius = UDim.new(0, 7)}, v3) 
			local make2 = tbl15.make	
 
			local tbl2 = {	
				Position = UDim2.fromOffset(57, 48),	
				Size = UDim2.fromOffset(48, 18), 
				BackgroundTransparency = 1,	
				Text = string.format("%.1fx", tbl15.G[player.UserId] or 1), 
				TextColor3 = Color3.fromRGB(183, 197, 232),	
				TextSize = 11	
			} 
	
			local enum2 = Enum 
			tbl2.Font = enum2.Font.GothamMedium 
			tbl2.TextXAlignment = enum2.TextXAlignment.Left 
			local v4 = make2("TextLabel", tbl2, v1)	
			local v5 = tbl15.make( 
				"TextButton", 
				{ 
					Position = UDim2.fromOffset(107, 54),	
					Size = UDim2.new(1, -119, 0, 7), 
					BackgroundColor3 = Color3.fromRGB(57, 65, 88), 
					Text = "",	
					BorderSizePixel = 0,	
					AutoButtonColor = false 
				}, 
				v1 
			)	
			tbl15.make("UICorner", {CornerRadius = UDim.new(1, 0)}, v5)	
			local v6 = tbl15.make( 
				"Frame", 
				{	
					Size = UDim2.new(((tbl15.G[player.UserId] or 1) - 1) / 2, 0, 1, 0), 
					BackgroundColor3 = Color3.fromRGB(100, 139, 255),	
					BorderSizePixel = 0 
				},	
				v5	
			) 
			tbl15.make("UICorner", {CornerRadius = UDim.new(1, 0)}, v6) 
 
			local function func(arg1) 
				local v1 = math.clamp(	
					(arg1 - v5.AbsolutePosition.X) / math.max(v5.AbsoluteSize.X, 1), 
					0,	
					1	
				) 
				tbl15.G[player.UserId] = math.floor((1 + v1 * 2) * 10 + 0.5) / 10	
				v6.Size = UDim2.new((tbl15.G[player.UserId] - 1) / 2, 0, 1, 0) 
				v4.Text = string.format("%.1fx", tbl15.G[player.UserId])	
	
				if tbl15.Active then 
					tbl15.apply(player)	
				end 
			end 
 
			local flag = false	
			v5.InputBegan:Connect(function(input) 
				if 
					input.UserInputType == Enum.UserInputType.MouseButton1 
						or input.UserInputType == Enum.UserInputType.Touch	
				then 
					local Position = input.Position 
					flag = true	
					func(Position.X)	
				end 
			end) 
			table.insert( 
				tbl15.C,	
				tbl15.U.InputChanged:Connect(function(input)	
					if 
						flag 
							and (input.UserInputType == Enum.UserInputType.MouseMovement	
								or input.UserInputType == Enum.UserInputType.Touch) 
					then	
						func(input.Position.X) 
					end	
				end)	
			) 
			table.insert( 
				tbl15.C, 
				tbl15.U.InputEnded:Connect(function(input) 
					if	
						input.UserInputType == Enum.UserInputType.MouseButton1 
							or input.UserInputType == Enum.UserInputType.Touch	
					then	
						flag = false 
					end	
				end) 
			)	
			v3.Activated:Connect(function()	
				tbl15.S[player.UserId] = not tbl15.S[player.UserId] 
				v3.Text = tbl15.S[player.UserId] and "✓" or ""	
				v3.BackgroundColor3 = 
					tbl15.S[player.UserId] and Color3.fromRGB(60, 145, 105) 
						or Color3.fromRGB(52, 60, 80) 
				tbl15.apply(player)	
				tbl15.updateStatus() 
			end) 
 
			local function func1()	
				local v2 = string.lower(tbl15.Search.Text) 
				v1.Visible = 
					v2 == ""	
						or string.find(string.lower(player.Name), v2, 1, true) ~= nil	
						or string.find(string.lower(player.DisplayName), v2, 1, true) ~= nil 
			end 
 
			table.insert(tbl15.C, tbl15.Search:GetPropertyChangedSignal("Text"):Connect(func1))	
			func1()	
		end 
 
		func(tbl15.Main, tbl15.Header)	
		func(tbl15.Bubble, tbl15.Bubble) 
		tbl15.Min.Activated:Connect(function()	
			tbl15.Main.Visible = false 
			tbl15.Bubble.Visible = true	
		end)	
		tbl15.Bubble.Activated:Connect(function() 
			tbl15.Bubble.Visible = false 
			tbl15.Main.Visible = true 
		end) 
	
		for _, player in ipairs(tbl15.P:GetPlayers()) do 
			func1(player)	
		end	
 
		table.insert(	
			tbl15.C, 
			tbl15.P.PlayerAdded:Connect(function(player)	
				task.defer(function()	
					if tbl15.E then 
						func1(player)	
					end 
				end) 
			end) 
		)	
		table.insert( 
			tbl15.C, 
			tbl15.P.PlayerRemoving:Connect(function(player) 
				tbl15.restore(player)	
				tbl15.S[player.UserId] = nil 
				tbl15.G[player.UserId] = nil 
	
				if tbl15.Rows[player.UserId] then	
					tbl15.Rows[player.UserId]:Destroy() 
					tbl15.Rows[player.UserId] = nil 
				end 
	
				tbl15.updateStatus()	
			end) 
		) 
		tbl15.updateStatus()	
	end 
	
	voiceChatTab:CreateToggle( 
		{	
			Name = "Mostrar interfaz de volumen",	
			CurrentValue = false, 
			Flag = "VCBoosterInterface", 
			Callback = function(value) 
				tbl15.build(value) 
			end,	
		} 
	)	
	local Players5 = game:GetService("Players")	
	local gameRef6 = game 
	RunService4 = gameRef6:GetService("RunService")	
	local gameRef7 
	PhysicsService, gameRef7 = game:GetService("PhysicsService"), game	
	Workspace = gameRef7:GetService("Workspace")	
	LocalPlayer9 = Players5.LocalPlayer 
	HitboxTab = Window:CreateTab("Hitbox", nil)	
	getgenv().HitboxSize = getgenv().HitboxSize or 15 
	getgenv().HitboxTransparency = getgenv().HitboxTransparency or 0.9 
	getgenv().HitboxStatus = false 
	getgenv().TeamCheck = getgenv().TeamCheck or false	
	getgenv().HitboxPartMode = getgenv().HitboxPartMode or false 
	vehicleHitboxes = {} 
	partHitboxes = {} 
	originalProperties = {}	
	hitboxConnection = nil 
	hitboxCharacterConnections = {} 
	pcall(function()	
		PhysicsService:RegisterCollisionGroup("NoCollision")	
		PhysicsService:CollisionGroupSetCollidable("NoCollision", "NoCollision", false) 
	end) 
 
	function applyNoCollision(arg1)	
		if arg1 and arg1:IsA("BasePart") then	
			pcall(function() 
				arg1.CollisionGroup = "NoCollision" 
			end)	
		end 
	end	
 
	local func39	
	
	saveOriginal, func39 = 
		function(arg1) 
			if not originalProperties[arg1] then 
				originalProperties[arg1] = { 
					Size = arg1.Size,	
					Transparency = arg1.Transparency, 
					BrickColor = arg1.BrickColor,	
					Material = arg1.Material,	
					CanCollide = arg1.CanCollide 
				}	
			end 
		end,	
		function(arg1)	
			local v1 = originalProperties[arg1] 
	
			if v1 and arg1 and arg1.Parent then 
				arg1.Size = v1.Size 
				arg1.Transparency = v1.Transparency 
				arg1.BrickColor = v1.BrickColor	
				arg1.Material = v1.Material 
				arg1.CanCollide = v1.CanCollide 
			end 
	
			originalProperties[arg1] = nil 
		end 
	
	local func40	
 
	restoreOriginal, func40 = 
		func39, 
		function(arg1, arg2)	
			if arg1[arg2] then	
				arg1[arg2]:Destroy() 
				arg1[arg2] = nil 
			end	
		end 
	
	local func41 
	
	destroyHitbox, func41 =	
		func40, 
		function(arg1, part1) 
			local vehicleHitbox = Instance.new("Part") 
			vehicleHitbox.Name = "VehicleHitbox" 
			vehicleHitbox.Size = Vector3.new(	
				getgenv().HitboxSize, 
				getgenv().HitboxSize,	
				getgenv().HitboxSize	
			) 
			vehicleHitbox.Transparency = getgenv().HitboxTransparency	
			vehicleHitbox.Anchored = false 
			vehicleHitbox.CanCollide = false	
			vehicleHitbox.Massless = true	
			vehicleHitbox.Parent = Workspace 
			vehicleHitbox.CFrame = part1.CFrame	
			local weldConstraint = Instance.new("WeldConstraint") 
			weldConstraint.Part0 = vehicleHitbox 
			weldConstraint.Part1 = part1 
			weldConstraint.Parent = vehicleHitbox	
			vehicleHitboxes[arg1] = vehicleHitbox 
		end 
 
	local func42	
 
	createVehicleHitbox, func42 = 
		func41,	
		function(arg1, parent, part1)	
			local jmodsHitbox = Instance.new("Part") 
			jmodsHitbox.Name = "JmodsHitbox" 
			jmodsHitbox.Size = Vector3.new( 
				getgenv().HitboxSize,	
				getgenv().HitboxSize,	
				getgenv().HitboxSize 
			) 
			jmodsHitbox.Transparency = getgenv().HitboxTransparency	
			jmodsHitbox.BrickColor = BrickColor.new("Really black") 
			jmodsHitbox.Material = Enum.Material.Neon	
			jmodsHitbox.Anchored = false 
			jmodsHitbox.CanCollide = false	
			jmodsHitbox.CanTouch = false	
			jmodsHitbox.Massless = true 
			jmodsHitbox.Parent = parent 
			jmodsHitbox.CFrame = part1.CFrame 
			local weldConstraint = Instance.new("WeldConstraint") 
			weldConstraint.Part0 = jmodsHitbox	
			weldConstraint.Part1 = part1 
			weldConstraint.Parent = jmodsHitbox	
			partHitboxes[arg1] = jmodsHitbox	
		end 
	
	createPartHitbox = func42 
	local func43	
	
	func43, updateHitboxes = 
		function()	
			for k in pairs(partHitboxes) do 
				destroyHitbox(partHitboxes, k) 
			end 
	
			for k1 in pairs(vehicleHitboxes) do 
				destroyHitbox(vehicleHitboxes, k1) 
			end 
	
			for k2 in pairs(originalProperties) do 
				restoreOriginal(k2) 
			end	
		end,	
		function() 
			if not getgenv().HitboxStatus then 
				return 
			end	
			for _, player in ipairs(Players5:GetPlayers()) do	
				if player ~= LocalPlayer9 then 
					local Character = player.Character 
					if Character then	
						local Humanoid = Character:FindFirstChildOfClass("Humanoid") 
						local HumanoidRootPart = Character:FindFirstChild("HumanoidRootPart")	
 
						if Humanoid and HumanoidRootPart and Humanoid.Health > 0 then	
							local v1 =	
								not getgenv().TeamCheck 
									or not LocalPlayer9.Team 
									or not player.Team 
									or player.Team ~= LocalPlayer9.Team 
							local v2 =	
								v1 
									and Vector3.new(	
										getgenv().HitboxSize,	
										getgenv().HitboxSize, 
										getgenv().HitboxSize	
									) 
									or Vector3.new(2, 2, 1)	
							local v3 = v1 and getgenv().HitboxTransparency or 1	
							local v4 = 
								v1 and BrickColor.new("Really black")	
									or BrickColor.new("Medium stone grey") 
							local v5 = v1 and Enum.Material.Neon or Enum.Material.Plastic 
 
							if not v1 then	
								local destroyHitboxRef = destroyHitbox 
								destroyHitboxRef(partHitboxes, player) 
								destroyHitboxRef(vehicleHitboxes, player) 
								restoreOriginal(HumanoidRootPart)	
							elseif getgenv().HitboxPartMode then 
								destroyHitbox(vehicleHitboxes, player) 
								restoreOriginal(HumanoidRootPart)	
	
								if 
									not partHitboxes[player] 
										or not partHitboxes[player].Parent 
										or not partHitboxes[player]:IsDescendantOf(Character)	
								then	
									destroyHitbox(partHitboxes, player) 
									createPartHitbox(player, Character, HumanoidRootPart) 
								end	
 
								local v6 = partHitboxes[player]	
 
								if v6 then	
									v6.Size = v2	
									v6.Transparency = v3 
									v6.BrickColor = v4 
									v6.Material = v5 
								end 
							else	
								destroyHitbox(partHitboxes, player) 
								local SeatPart = Humanoid.SeatPart	
	
								if SeatPart then 
									restoreOriginal(HumanoidRootPart)	
 
									if	
										not vehicleHitboxes[player]	
											or not vehicleHitboxes[player].Parent 
									then	
										destroyHitbox(vehicleHitboxes, player) 
										createVehicleHitbox(player, SeatPart) 
									end 
	
									local v7 = vehicleHitboxes[player] 
 
									if v7 then 
										v7.Size = v2	
										v7.CFrame = SeatPart.CFrame 
										v7.Transparency = v3 
										v7.BrickColor = v4	
										v7.Material = v5	
										local WeldConstraint = v7:FindFirstChildOfClass( 
											"WeldConstraint" 
										) 
	
										if WeldConstraint and WeldConstraint.Part1 ~= SeatPart then	
											WeldConstraint:Destroy() 
											local weldConstraint = Instance.new("WeldConstraint") 
											weldConstraint.Part0 = v7	
											weldConstraint.Part1 = SeatPart 
											weldConstraint.Parent = v7	
										end 
									end	
								else	
									destroyHitbox(vehicleHitboxes, player) 
									saveOriginal(HumanoidRootPart) 
									HumanoidRootPart.Size = v2 
									HumanoidRootPart.Transparency = v3 
									HumanoidRootPart.BrickColor = v4	
									HumanoidRootPart.Material = v5 
									HumanoidRootPart.CanCollide = false	
								end	
							end 
	
							if not getgenv().HitboxPartMode then 
								for _, descendant in ipairs(Character:GetDescendants()) do	
									if descendant:IsA("BasePart") then	
										applyNoCollision(descendant) 
									end	
								end 
							end 
						end 
					else	
						local destroyHitboxRef1 = destroyHitbox 
						destroyHitboxRef1(partHitboxes, player) 
						destroyHitboxRef1(vehicleHitboxes, player) 
					end	
				end 
			end 
		end	
	
	local func44 
 
	resetHitboxes, func44 = 
		func43,	
		function()	
			if hitboxConnection then 
				hitboxConnection:Disconnect() 
				hitboxConnection = nil	
			end 
	
			resetHitboxes() 
			updateHitboxes()	
			hitboxConnection = RunService4.Heartbeat:Connect(function()	
				if getgenv().HitboxStatus then 
					updateHitboxes() 
				end 
			end) 
		end	
 
	local func45	
	
	startHitboxes, func45 = 
		func44,	
		function(player) 
			if hitboxCharacterConnections[player] then	
				hitboxCharacterConnections[player]:Disconnect()	
			end 
			hitboxCharacterConnections[player] = player.CharacterAdded:Connect(function(character)	
				task.spawn(function() 
					character:WaitForChild("HumanoidRootPart", 10) 
					character:WaitForChild("Humanoid", 10) 
					task.wait(0.3)	
 
					if getgenv().HitboxStatus and player.Character == character then 
						local destroyHitboxRef = destroyHitbox 
						destroyHitboxRef(partHitboxes, player)	
						destroyHitboxRef(vehicleHitboxes, player) 
						updateHitboxes() 
					end	
				end)	
			end) 
		end 
 
	local GetPlayers, ipairsRef, players5	
	GetPlayers, bindHitboxCharacter, ipairsRef, players5 =	
		Players5.GetPlayers, 
		func45, 
		ipairs,	
		Players5 
	
	for _, v2 in ipairsRef(GetPlayers(players5)) do 
		if v2 ~= LocalPlayer9 then	
			bindHitboxCharacter(v2)	
		end 
	end 
 
	Players5.PlayerAdded:Connect(function(player) 
		if player ~= LocalPlayer9 then	
			bindHitboxCharacter(player) 
		end	
	end)	
	Players5.PlayerRemoving:Connect(function(player) 
		if hitboxCharacterConnections[player] then	
			hitboxCharacterConnections[player]:Disconnect() 
			hitboxCharacterConnections[player] = nil	
		end	
 
		local destroyHitboxRef = destroyHitbox	
		destroyHitboxRef(partHitboxes, player) 
		destroyHitboxRef(vehicleHitboxes, player) 
	end) 
end	
 
HitboxTab:CreateToggle( 
	{ 
		Name = "Hitbox Expander",	
		CurrentValue = false, 
		Flag = "HitboxToggle", 
		Callback = function(value)	
			getgenv().HitboxStatus = value	
			if value then 
				startHitboxes() 
			else 
				if hitboxConnection then	
					hitboxConnection:Disconnect()	
					hitboxConnection = nil 
				end 
				resetHitboxes()	
			end 
		end,	
	} 
)	
HitboxTab:CreateToggle(	
	{ 
		Name = "evitar kick(no mod pj)", 
		CurrentValue = false, 
		Flag = "HitboxPartModeToggle", 
		Callback = function(value)	
			getgenv().HitboxPartMode = value 
			if getgenv().HitboxStatus then	
				startHitboxes()	
			end 
		end,	
	} 
)	
HitboxTab:CreateToggle(	
	{ 
		Name = "Team Checker",	
		CurrentValue = false, 
		Flag = "TeamCheckToggle", 
		Callback = function(value) 
			getgenv().TeamCheck = value	
			if getgenv().HitboxStatus then 
				updateHitboxes() 
			end 
		end,	
	} 
) 
HitboxTab:CreateSlider(	
	{	
		Name = "Tamaño del Hitbox", 
		Range = {2, 500}, 
		Increment = 1, 
		Suffix = "studs",	
		CurrentValue = getgenv().HitboxSize,	
		Flag = "HitboxSizeSlider", 
		Callback = function(value) 
			getgenv().HitboxSize = value	
		end, 
	}	
) 
HitboxTab:CreateSlider(	
	{	
		Name = "Transparencia", 
		Range = {0, 1}, 
		Increment = 0.05, 
		CurrentValue = getgenv().HitboxTransparency, 
		Flag = "HitboxTransparencySlider",	
		Callback = function(value) 
			getgenv().HitboxTransparency = value	
		end,	
	} 
)	
_G.Window = Window 
loadstring(game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Hop"))()	
TelekinesisTab = Window:CreateTab("Telekinesis")	
local flag29 = false 
TelekinesisTab:CreateButton(	
	{ 
		Name = "Cargar Telekinesis", 
		Callback = function() 
			if flag29 then	
				return 
			end 
 
			local getgenvRef = getgenv	
			flag29 = true 
			getgenvRef().TelekinesisTab = TelekinesisTab 
			getgenv().Rayfield = module	
			loadstring(	
				game:HttpGet( 
					"https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/telekinesis" 
				) 
			)()	
			module:Notify(	
				{Title = "Telekinesis", Content = "Script cargado correctamente", Duration = 3} 
			) 
		end,	
	} 
)	
_G.Window = Window 
loadstring(	
	game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/TPSYSTEM")	
)() 
loadstring( 
	game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/condonxdd") 
)() 
_G.Window = Window	
loadstring( 
	game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/creditos")	
)()	
loadstring( 
	game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Remote")	
)() 
loadstring(	
	game:HttpGet("https://raw.githubusercontent.com/JoaoMods26/mods/refs/heads/main/Notificaciones")	
)()
